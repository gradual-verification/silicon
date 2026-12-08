// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

package viper.silicon.logger

import org.slf4j.LoggerFactory
import spray.json._
import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.decider.PathConditionStack
import viper.silicon.interfaces.state.Chunk
import viper.silicon.logger.LogConfigProtocol._
import viper.silicon.logger.records.SymbolicRecord
import viper.silicon.logger.records.data._
import viper.silicon.logger.records.scoping.{CloseScopeRecord, OpenScopeRecord, ScopingRecord}
import viper.silicon.logger.records.structural.BranchingRecord
import viper.silicon.logger.renderer.SimpleTreeRenderer
import viper.silicon.resources.{FieldID, PredicateID}
import viper.silicon.state.BasicChunk
import viper.silicon.state.BasicChunkIdentifier
import viper.silicon.state.QuantifiedBasicChunk
import viper.silicon.state.QuantifiedFieldChunk
import viper.silicon.state.Identifier
import viper.silicon.state.State
import viper.silicon.state.SimpleIdentifier
import viper.silicon.state.SuffixedIdentifier
import viper.silicon.state.terms._
import viper.silicon.state.terms.predef.`?r`
import viper.silicon.{Config, Map}
import viper.silver.ast
import viper.silver.ast.{Exp, Member, TranslatedPosition}
import viper.silver.parser.PKwOp.Setminus
import viper.silver.verifier.VerificationError

import java.util.concurrent.atomic.AtomicInteger
import scala.annotation.elidable
import scala.annotation.elidable._
import scala.annotation.tailrec
import scala.collection.concurrent.TrieMap
import scala.collection.immutable
import scala.collection.mutable
import scala.util.{Failure, Success, Try}

/**
  * ================================
  * SymbExLogger Usage
  * ================================
  * The SymbExLogger has to be enabled by passing `--ideModeAdvanced` to Silicon.
  * Unless otherwise specified, the default logConfig will be used (viper.silicon.logger.LogConfig.default()):
  * All logged records will be included in the report, but store, heap, and path conditions will be omitted.
  *
  * A custom logConfig can be used by passing `--logConfig <pathToLogConfig>` to Silicon. The logConfig has to be valid
  * JSON in the following format:
  * {
  *   "isBlackList": false,
  *   "includeStore": false,
  *   "includeHeap": false,
  *   "includeOldHeap": false,
  *   "includePcs": false,
  *   "recordConfigs": [
  *     {
  *       "kind": "method"
  *     },
  *     {
  *       "kind": "execute",
  *       "value": "a := 1"
  *     }
  *   ]
  * }
  *
  * isBlackList: specifies whether recordConfigs should be interpreted as a black- or whitelist
  * includeStore: specifies whether store information for each record (that offers it) should be included
  * includeHeap: specifies whether heap information for each record (that offers it) should be included
  * includeOldHeap: specifies whether old heap information for each record (that offers it) should be included
  * includePcs: specifies whether path condition information for each record (that offers it) should be included
  * recordConfigs: array of recordConfig
  * recordConfig.kind: string with which each SymbolicRecord.toTypeString() is matched against
  * recordConfig.value: optional string with which each SymbolicRecord.toSimpleString() is matched against
  *
  * Therefore, the above example leads to the following logger behavior:
  * - No store, heap, old heap, and path condition information will be present in the report
  * - By interpreting recordConfigs as whitelist, all records of type MethodRecord will be included in the report as
  *   well as any ExecuteRecord with statement "a := 1" (all other ExecuteRecords will be omitted)
  */

/**
 * ================================
 * SymbExLogger Architecture
 * ================================
 * Overall concept:
 * 1) [[SymbExLogger]]:
 *    SymbExLogger is the root log for a verification run. Implementers of SymbExLogger define how to make a
 *    [[MemberSymbExLogger]]: the log for a method/function/predicate (member). Contains a map of members logs.
 *    The default implementation is [[NoopSymbExLog]], which ignores all log records. When the symbolic execution logger
 *    is enabled, [[SymbExLog]] is used instead. It instantiates the member loggers as MemberSymbExLog, which records
 *    all log records in memory.
 *    [[viper.silicon.verifier.MainVerifier]] owns the root SymbExLogger, from which member logs can be created.
 * 2) [[MemberSymbExLogger]]:
 *    Handles the log for a member. Most important methods: openScope/closeScope/insertBranchPoint. To 'start'
 *    a record use openScope, to finish the recording use closeScope. For each execution path, there should be a
 *    closeScope for each openScope. Due to branching this means that there might be multiple closeScopes for a
 *    openScope, because the scope has to be closed on each branch. However to support verification failures, the log
 *    does not have to be complete. In case of a missing close scope record, the scope will be closed immediately
 *    before an outer close scope record.
 *    The default implementation is [[NoopMemberSymbExLog]], which ignores all log records. When the symbolic execution
 *    logger is enabled, [[MemberSymbExLog]] is used instead, which records all log records in memory.
 *    Each [[viper.silicon.verifier.Verifier]] owns a [[MemberSymbExLog]] for the member it is currently verifying.
 *    [[viper.silicon.verifier.DefaultMainVerifier]] also owns a [[MemberSymbExLog]], since it also verifies members
 *    itself.
 * 3) Records:
 *    There are scoping records representing open and close scope in the log. These records will be automatically
 *    inserted in the log by SymbExLogger depending on other records.
 *    Structural records represent branching and joining in the resulting log. JoiningRecords are inserted as regular
 *    data records, BranchingRecords are inserted using the special interface (insertBranchPoint, markReachable,
 *    switchToNextBranch, and endBranchPoint).
 *    Data records represent symbolic primitives (execute, evalute, consume, produce) as well as executions of some
 *    algorithms of the symbolic execution engine. Inserting a data record automatically creates a scope for it. Each
 *    subsequent log entry is assumped to be in the scope until scopeClose is invoked.
 *
 *    Example to illustrate the way a silver program is logged:
 *    Assume the following silver code:
 *
 *    method m() {
 *      var a: Int
 *      a := 1
 *      a := a+2
 *    }
 *
 *    This results in a log that can be visualized as a
 *    simple tree (see: SimpleTreeRenderer) as follows:
 *
 *    method m
 *      WellformednessCheck null
 *      execute var a: Int
 *      execute a := 1
 *        evaluate 1
 *      execute a := a + 2
 *        evaluate a + 2
 *          evaluate a
 *          evaluate 2
 *
 *    The order of insert/collapse is as follows:
 *    openScope(method m),
 *    openScope(WellformednessCheck null), closeScope(WellformednessCheck null),
 *    openScope(execute var a), closeScope(execute var a), openScope(execute a := 1), openScope(evaluate 1),
 *    closeScope(evaluate 1), closeScope(execute a := 1),
 *    openScope(execute a := a + 2), openScope(evaluate a + 2), openScope(evaluate a) closeScope(evaluate a),
 *    openScope(evaluate 2), closeScope(evaluate 2), closeScope(evaluate a + 2), closeScope(execute a := a + 2),
 *    closeScope(method m)
 *
 *    CloseScope basically 'removes one indentation', i.e., brings you one level higher in the tree.
 */

/**
  * ================================
  * GUIDE FOR ADDING RECORDS TO SymbExLogger
  * ================================
  *
  * SymbExLogger records calls to several symbolic primitives (execute, evalute, produce, consume) as well as algorithms
  * of Silicon. By default, only the current state, context and parameters of the primitives are stored (if configured
  * in logConfig).
  * If you want to get more information from certain structures, there are several ways to store additional
  * info:
  *
  * 1) Store the information as a CommentRecord.
  * 2) Implement a customized record.
  *
  * Use of CommentRecord (1):
  * At the point in the code where you want to add the comment, call
  * //val id = symbExLog.openScope(new CommentRecord(my_info, σ, c)
  * //symbExLog.closeScope(id)
  * σ is the current state (AnyRef, but should be of type State[_,_,_] usually), my_info
  * is a string that contains the information you want to store, c is the current
  * context. If you want to store more information than just a string, consider (2).
  *
  * Use of custom Records (2):
  * For already existing examples of data records, have look at records/data. In particular ProverAssertRecord might be
  * of interested, because it shows how additional info can be stored and inserted into RecordData during report
  * creation.
  * Inserting new structure records might be a bit more involved, depending on the use case.
  * As an example, the joining (e.g. occurring in pure conditional expressions) is discussed next:
  * Silicon uses Joiner to join execution after an execution block. A JoiningRecord is created at the beginning of the
  * Joiner and added to the log by calling:
  * // val uidJoin = symbExLog.openScope(joiningRecord)
  * After executing the block and joining the execution, the following call to the SymbExLogger is made to close the
  * join scope:
  * // symbExLog.closeScope(uidJoin)
  * Although JoiningRecord is a structural record and joining in symbolic execution has significant impact on the
  * execution structure, JoiningRecord behalves almost as a data record in SymbExLogger:
  * Due to the design that each data record (and joining record) causes a scope and the scope contains all
  * subexpressions, it naturally follows that branching records and their branches inside a join scope will be joined
  * because they are part of join's scope and the scope eventually ends.
  * Hence, of more interest is branching (which most likely occurs in every join scope):
  * If the execution is branched (occurs in Brancher as well as in Executor when following more than one branch) the
  * logger has to be informed about it in order that records on the individual branches are correctly logged.
  * To do so, the following call creates a new branch point with a number of branches that result out of it (but aren't
  * necessarily all reachable):
  * // val uidBranchPoint = symbExLog.insertBranchPoint(2, Some(condition))
  * All records that will subsequently be inserted will be assigned to the first branch.
  * As soon as the execution of the first branch is complete, the logger needs to switch to the next branch:
  * // symbExLog.switchToNextBranch(uidBranchPoint)
  * When the execution of all branches is done, the branch point is concluded:
  * // symbExLog.endBranchPoint(uidBranchPoint)
  * Because the existence as well as non-existence of records on a branch does not imply reachability, the logger
  * needs to be explicitly informed for each branch that is reachable:
  * // symbExLog.markReachable(uidBranchPoint)
  */

/** How a front end describes an error record in the JSON log (message and, if known, source position). */
case class JsonError(message: String, line: Option[Int] = None, column: Option[Int] = None)

/** What a domain function denotes in a front end's encoding of an algebraic datatype (ADT), of slices and arrays, or
  * of types, as a domain, as reported by [[SymbExLogger.domainFunctionRole]], so that terms applying it can be printed
  * in the front end's syntax. Clause and field names are source names. */
sealed trait DomainFunctionRole

object DomainFunctionRole {
  /** Builds a value of `clause` from the values of its `fields`, in this order: `clause{field: value, ...}`. The
    * clause's name is the one the member's source uses, e.g. qualified by a package. */
  case class Constructor(clause: String, fields: Seq[String]) extends DomainFunctionRole
  /** The value of `field` of a value: `value.field`. */
  case class Destructor(field: String) extends DomainFunctionRole
  /** The tag of a value, which identifies the clause that built it. Compared with a [[ClauseTag]], it is the
    * discriminator `value.isClause`. */
  case object Tag extends DomainFunctionRole
  /** The tag of the values that `clause` builds. */
  case class ClauseTag(clause: String) extends DomainFunctionRole
  /** The rank of a value, which is larger than the rank of the values of its fields: `len(value)`. */
  case object Rank extends DomainFunctionRole
  /** The default (zero) value of the datatype. */
  case object Default extends DomainFunctionRole
  /** The length of a slice, or of an array whose elements are in the heap: `len(value)`. */
  case object Length extends DomainFunctionRole
  /** The capacity of a slice: `cap(value)`. */
  case object Capacity extends DomainFunctionRole
  /** The array whose elements a slice consists of. It has no syntax of its own: an element of the slice is written
    * with the slice ([[ArrayElement]]). */
  case object SliceArray extends DomainFunctionRole
  /** The index in its array ([[SliceArray]]) of the first element of a slice. It has no syntax of its own either. */
  case object SliceOffset extends DomainFunctionRole
  /** The location of an element of an array whose elements are in the heap, from the array and an index. The
    * location of element `i` of a slice `s` is the one with `s`'s offset plus `i` ([[FunctionRole.Sum]]) in `s`'s
    * array: it is written `s[i]`, as an element of an array that a pointer points to ([[FunctionRole.PointedArray]])
    * is, and it is the value that a field of a [[SymbExLogger.isPointerTarget pointer target]] holds there. */
  case object ArrayElement extends DomainFunctionRole
  /** A type of the source, which the function builds from the types that are its arguments: written with the
    * arguments between the parts of `syntax`, which has one part more than there are arguments, e.g. `Seq("*", "")`
    * for Gobra's pointer types `*T`. As a value, the type is written as a type expression, `type[*T]`. */
  case class Type(syntax: Seq[String]) extends DomainFunctionRole
  /** Whether the first argument, a type ([[Type]]), implements the second. It has no syntax of its own: Gobra checks
    * it for a type assertion ([[FunctionRole.Asserted]]). */
  case object Subtype extends DomainFunctionRole
}

/** What a function of the Viper program denotes in a front end's encoding, as reported by
  * [[SymbExLogger.functionRole]]: a function that the source does not have, with which e.g. Gobra encodes slices
  * and arrays, so that terms applying it can be printed in the front end's syntax. */
sealed trait FunctionRole

object FunctionRole {
  /** The sum of the two arguments: `(left + right)`. */
  case object Sum extends FunctionRole
  /** The array whose elements are in the heap that the argument, a pointer to the array, points to. It has no
    * syntax of its own: the elements and the length of the array are written with the pointer, as Go allows,
    * e.g. `p[i]` and `len(p)`, and `a[i]` for the pointer `&a`. */
  case object PointedArray extends FunctionRole
  /** The elements of the argument, an array value, as a sequence: `seq(array)`. An element and the length of the
    * sequence are those of the array, `array[i]` and `len(array)`. */
  case object ArrayElements extends FunctionRole
  /** The elements of the argument, a slice, as a sequence: `seq(slice)`. */
  case object SliceElements extends FunctionRole
  /** A slice of the first argument, a slice or an array that a pointer points to ([[PointedArray]]), from the
    * second argument up to the third, with the capacity up to the fourth if there is one: `s[low:high]`, or
    * `s[low:high:max]`. */
  case object Slicing extends FunctionRole
  /** The value `nil`, e.g. of a slice type. */
  case object NilValue extends FunctionRole
  /** The second argument, which the function returns once it has asserted the first, e.g. Gobra's type assertion
    * `v.(T)`, which asserts that the dynamic type of `v` implements `T` ([[DomainFunctionRole.Subtype]]). */
  case object Asserted extends FunctionRole
  /** The dynamic type of the argument, a value of an interface type: `typeOf(value)`. */
  case object DynamicType extends FunctionRole
}

/** What a node of the Viper program has of the variable of the source that it stands for, as reported by
  * [[SymbExLogger.variableRole]]. */
sealed trait VariableRole

object VariableRole {
  /** The value of the variable: the node is printed as the variable, `x`. */
  case object Value extends VariableRole
  /** The address of the variable, whose value is in the heap, in a field that is a
    * [[SymbExLogger.isPointerTarget pointer target]]: the node is printed as `&x`, and that field of it as `x`. */
  case object Address extends VariableRole
}

/** How the source applies a predicate or a function: by its name, and with its first argument written before the
  * name if that is its receiver ([[SymbExLogger.hasReceiver]]). */
private[logger] case class SourceMember(name: String, hasReceiver: Boolean)

/** The logged states of a member as [[MemberSymbExLogger.annotateSource]] arranges them, in the order and with
  * the branching of the symbolic execution, and the comments that it writes about them. */
private[logger] object SourceAnnotation {
  sealed trait Node

  /** A logged state that is shown at `line`: `state`, which `record` has. It is the state after a logged statement
    * that ends at the line, or the state in which the body of the member starts, at the line that opens the body;
    * of several consecutive ones at the line, it is the last one. Or it is the state in which an error was reported,
    * at the line at which the error is. `previousPCs` are the path conditions of the logged state before it (before
    * the first of them). */
  case class Visit(line: Int, record: DataRecord, state: State, previousPCs: InsertionOrderedSet[Term]) extends Node {
    /** The error that was reported in the state, if it is the state of an error. */
    def error: Option[ErrorRecord] = Some(record).collect { case error: ErrorRecord => error }
  }

  /** A point at which the symbolic execution branched, with the logged states of each branch, of which at least
    * one has some. `condition` holds in the first of two branches and does not hold in the second; without it, the
    * branches follow the edges that leave a block of the control flow graph. */
  case class Fork(condition: Option[Term], branches: Vector[Seq[Node]]) extends Node

  /** A part of a comment. Unless it `isAtomic`, it needs parentheses as a part of a larger one. */
  case class Rendering(text: String, isAtomic: Boolean) {
    def embedded: String = if (isAtomic) text else "(" + text + ")"
  }

  /** The comments that a log adds to a line of the source: those that show the `states` that are logged at the
    * line, each on a line of its own after the line, and `definitions` at the end of the line. */
  case class LineComments(states: Seq[String], definitions: Option[String])

  /** The conjunction of `conjuncts` as the source writes it, `a && b`, and `true` if there are none. The formatters
    * print every operation in parentheses. A conjunct only keeps them where it needs them as an operand of `&&`:
    * if it is an operation that binds weaker (`||`, `==>`, `? :`), or a quantifier, whose body extends as far as
    * possible. */
  def conjunction(conjuncts: Seq[String]): Rendering = conjuncts.map(withoutParentheses) match {
    case Seq() => Rendering("true", isAtomic = true)
    // on its own, it has no parentheses either: only a larger comment puts an operation in parentheses again
    case Seq(only) => Rendering(only, isAtomic = conjuncts.head == only && !bindsWeakerThanAnd(only))
    case operations =>
      val operands = operations.map(operation => Rendering(operation, !bindsWeakerThanAnd(operation)).embedded)
      Rendering(operands.mkString(" && "), isAtomic = false)
  }

  private def bindsWeakerThanAnd(operation: String): Boolean =
    outsideBrackets(operation, " || ", " ==> ", " ? ", " :: ").nonEmpty

  /** `text` without the parentheses around all of it, if it has them. */
  private def withoutParentheses(text: String): String = {
    val open = nesting(text)
    val isEnclosed = text.length > 1 && text.head == '(' && text.last == ')' && (1 until text.length).forall(open(_) > 0)
    if (isEnclosed) text.substring(1, text.length - 1) else text
  }

  /** The positions in `text` at which one of `operators` starts outside of all brackets. */
  def outsideBrackets(text: String, operators: String*): Seq[Int] = {
    val open = nesting(text)
    text.indices.filter(index => open(index) == 0 && operators.exists(text.startsWith(_, index)))
  }

  /** How many brackets are open before each character of `text`. */
  private def nesting(text: String): IndexedSeq[Int] = text.scanLeft(0) {
    case (depth, '(' | '[' | '{') => depth + 1
    case (depth, ')' | ']' | '}') => depth - 1
    case (depth, _) => depth
  }
}

case object SymbExLogger {
  def ofConfig(config: Config): SymbExLogger[_ <: MemberSymbExLogger] = {
    if (config.ideModeAdvanced())
      SymbExLog(parseLogConfig(config))
    else
      NoopSymbExLog
  }

  private lazy val textLogger = LoggerFactory.getLogger(classOf[SymbExLogger[_]])

  private def parseLogConfig(config: Config): LogConfig = {
    val logConfigPath = config.logConfig.getOrElse(return LogConfig.default())
    val source = Success(logConfigPath).map(path => scala.io.Source.fromFile(path))
    val fileContent = source.map(s => s.getLines().mkString)
    val jsonAst = fileContent.flatMap(content => Try(content.parseJson))
    val logConfig = jsonAst.flatMap(ast => Try(ast.convertTo[LogConfig]))
    logConfig match {
      case Success(convertedConfig) => convertedConfig
      case Failure(err) =>
        textLogger.warn(
          s"Could not parse the configuration for the symbolic execution logger at $logConfigPath: " +
          s"${err.getMessage} The default configuration will be used instead.")
        LogConfig.default()
    }
  }

  // This method exists because IntelliJ cannot find MemberSymbExLogger.main
  def m(memberSymbExLogger: MemberSymbExLogger): MemberRecord = memberSymbExLogger.main

  val loggers: mutable.Map[MemberSymbExLogger, Unit] = TrieMap[MemberSymbExLogger, Unit]()

  var sourceNameFinder: Option[ast.Node => Option[String]] = None

  /** Set by a front end in whose source the name of a declaration depends on where it is used: the name that the
    * source of a member has for the function, predicate or variable that a node of the Viper program declares or
    * applies, or None if that source has no name for it. E.g. a file of a Go program names what another package
    * declares with the name that it imports the package by, `pkg.x`. The log of a member is written with these
    * names, and without this with those of [[sourceNameFinder]]. */
  var sourceNameInMember: Option[(ast.Node, ast.Member) => Option[String]] = None

  /** Set by a front end whose source declares the types of variables: the type of the variable of the source that a
    * node of the Viper program declares, as the source of the member whose log is printed writes it, e.g. `int32`
    * for the declaration of the variable of a quantifier `forall i int32 :: ...`, or the type of the collection
    * literal of the source that a node encodes, e.g. `seq[int32]` for `seq[int32]{}` or `seq[int32]{x}`. The log
    * writes the variables of quantifiers and the literals of collections with it. A type can depend on that member,
    * e.g. a type of another package is qualified as the member's file imports the package. */
  var sourceTypeFinder: Option[(ast.Node, ast.Member) => Option[String]] = None

  /** Set by a front end that encodes algebraic datatypes as domains: what a domain function declaration denotes
    * in that encoding, if anything, in the source of the member whose log is printed. Names can depend on that
    * member, e.g. a constructor of a datatype from another package is qualified as the member's file imports it. */
  var domainFunctionRole: Option[(ast.DomainFunc, ast.Member) => Option[DomainFunctionRole]] = None

  /** Set by a front end that encodes parts of its source with functions of the Viper program that the source does
    * not have, e.g. Gobra slices and arrays: what such a function declaration denotes, if anything. */
  var functionRole: Option[ast.Function => Option[FunctionRole]] = None

  /** Set by a front end that does not encode every variable of the source as a local variable with its value:
    * what a node of the Viper program has of the variable of the source that it stands for and is named after
    * ([[sourceNameFinder]]), if it stands for one. It is asked about local variables and their declarations, and
    * about functions and their applications. E.g. Gobra encodes a variable whose address can be taken as a local
    * variable with its address, and a global variable as a function without arguments. */
  var variableRole: Option[ast.Node => Option[VariableRole]] = None

  /** Set by a front end that encodes the pointers of the source as references: whether a field of the Viper
    * program holds, for a pointer, the value that it points to, so that the location `p.field` is `*p` in the
    * source. Chunks of other fields with a receiver that is not a field of a struct are printed by their encoding,
    * as `{receiver}#field`, and so are all such chunks if no front end sets this. */
  var isPointerTarget: Option[ast.Field => Boolean] = None

  /** Set by a front end whose source has predicates and functions with a receiver: whether the predicate or
    * function that `node` declares or applies (a predicate, a predicate access, a function or a function
    * application) is one, so that the source applies it as `receiver.name(arguments)`. In the Viper program, the
    * receiver is its first argument. E.g. Gobra's predicates and pure methods of a type have a receiver. */
  var hasReceiver: Option[ast.Node => Boolean] = None
  var isRecordLogged: Option[AfterExecuteRecord => Boolean] = None

  /** Set by a front end that knows the errors of the verification: the one of them that an error which Silicon
    * logged ([[ErrorRecord]]) is, if it is one. Silicon logs an error whenever it creates a failure, and not every
    * failure becomes a part of the result of the verification: not the one of an attempt that Silicon repeats, and
    * some are created before the check that they are for. The error of the verification can also be another one
    * than the logged error, e.g. after a plugin transformed it. The log of a member only shows the errors that the
    * front end finds, at their positions (and without a front end, all that Silicon logged in a last attempt, at
    * their own positions). */
  var reportedError: Option[VerificationError => Option[VerificationError]] = None

  /** Set by a front end whose source does not open the body of a method where the body of the Viper method starts:
    * the statement of the method that starts where the source opens the body, e.g. the encoding of the block of a
    * function of Go, which starts at its opening brace, or None for a method whose body the source does not have.
    * The state in which the body starts is logged at the line at which this statement starts. */
  var bodyStart: Option[ast.Method => Option[ast.Stmt]] = None

  /** `source`, the text of a file, with the comments of the logs of members that the file declares: for each of
    * `logs`, those that [[MemberSymbExLogger.annotateSource]] describes. The logs are applied together because they
    * add lines, and each of them refers to the lines of `source`. Where several logs have comments for a line, the
    * comments follow each other in the order of `logs`. */
  def annotateSource(source: String, logs: Seq[MemberSymbExLogger]): String = {
    val lines = source.split("\n", -1)
    val comments = logs.map(_.sourceComments(lines.length))
    // A comment must neither continue on a further line nor end a block comment that its line is a part of.
    def comment(text: String): String = "// " + text.replaceAll("\\s*[\\r\\n]+\\s*", " ").replace("*/", "* /")
    def indentation(line: String): String = line.takeWhile(character => character == ' ' || character == '\t')
    lines.zipWithIndex.map { case (line, index) =>
      val (code, carriageReturn) = if (line.endsWith("\r")) (line.dropRight(1), "\r") else (line, "")
      val atLine = comments.flatMap(_.get(index + 1))
      val definitions = atLine.flatMap(_.definitions).map(definition => " " + comment(definition))
      // The comments on lines of their own are indented like the line that they follow, or like the next line with
      // text if that one is indented more: they are then in a block that the line opens, e.g. the body of a member.
      lazy val indented = {
        val own = indentation(code)
        lines.iterator.drop(index + 1).find(_.trim.nonEmpty).map(indentation)
          .filter(next => next.length > own.length && next.startsWith(own)).getOrElse(own)
      }
      val states = atLine.flatMap(_.states).map(state => "\n" + indented + comment(state) + carriageReturn)
      code + definitions.mkString + carriageReturn + states.mkString
    }.mkString("\n")
  }

  def sourceName(node: ast.Node): Option[String] = sourceNameFinder.flatMap(_(node))

  def displayName(node: ast.Node, encodedName: String): String =
    sourceName(node).getOrElse(encodedName)

  def isFreshNameVar(t: Term): Boolean = {
    t match {
      case Var(SuffixedIdentifier(prefix, separator, suffix), _, _) => prefix.name.matches("""fn\$\$\d+""")
      case _ => false
    }
  }

  def isBigNVar(t: Term): Boolean = {
    t match {
      case Var(SuffixedIdentifier(prefix, separator, suffix), _, _) => prefix.name.matches("""N\d+""")
      case _ => false
    }
  }

  /** Whether a variable of the Viper program with this name is a temporary of Gobra's encoding, which does not
    * occur in the source program ([[isFreshNameVar]], [[isBigNVar]]). */
  def isTemporaryName(name: String): Boolean = name.matches("""fn\$\$\d+|N\d+""")
}

abstract class SymbExLogger[Log <: MemberSymbExLogger]() {
  /** Collection of logged Method/Predicates/Functions. */
  protected var members: immutable.Map[ast.Member, Log] = Map.empty
  protected var closed: Boolean = false
  def isClosed: Boolean = closed
  protected val uidCounter: AtomicInteger = new AtomicInteger(0)

  protected def newEntityLogger(member: ast.Member, pcs: PathConditionStack): Log

  def freshUid(): Int = uidCounter.getAndIncrement()

  def whenEnabled(f: => Unit): Unit = f

  def logs: Iterable[Log] = members.values

  /** Add a new log for a method, function or predicate (member).
    *
    * @param member Either a MethodRecord, PredicateRecord or a FunctionRecord.
    * @param pcs    Current path conditions.
    */
  @elidable(INFO)
  def openMemberScope(member: ast.Member, pcs: PathConditionStack): Log = {
    val log = newEntityLogger(member, pcs)

    synchronized {
      if (isClosed) {
        // If we time out and close the log, but somehow manage to race to move on to a new member in time, the log is
        // closed so the records are not vacuously recorded, and the log is not added to the map of logs.
        log.close()
      } else {
        members += member -> log
      }
    }

    log.openMemberScope()
    log
  }

  def close(): Unit =
    synchronized {
      members.values.foreach(_.close())
    }
}

case object NoopSymbExLog extends SymbExLogger[NoopMemberSymbExLog.type] {
  override def newEntityLogger(member: Member, pcs: PathConditionStack): NoopMemberSymbExLog.type =
    NoopMemberSymbExLog

  override def whenEnabled(f: => Unit): Unit = {}

  override def openMemberScope(member: Member, pcs: PathConditionStack): NoopMemberSymbExLog.type =
    NoopMemberSymbExLog
}

case class SymbExLog(logConfig: LogConfig) extends SymbExLogger[MemberSymbExLog]() {
  override def newEntityLogger(member: ast.Member, pcs: PathConditionStack): MemberSymbExLog =
    new MemberSymbExLog(this, logConfig, member, pcs)

  /**
    * Simple string representation of the logs.
    */
  def toSimpleTreeString: String = {
    val simpleTreeRenderer = new SimpleTreeRenderer()
    simpleTreeRenderer.render(members.values)
  }
}

abstract class MemberSymbExLogger(log: SymbExLogger[_],
                                  val member: ast.Member,
                                  val pcs: PathConditionStack) {
  protected def logRecords: Seq[SymbolicRecord]
  protected def appendDataRecord(r: DataRecord): Unit
  protected def appendScopingRecord(r: ScopingRecord, ignoreBranchingStack: Boolean = false): Unit
  protected def appendBranchingRecord(r: BranchingRecord): Unit

  protected def doSwitchToNextBranch(uidBranchPoint: Int): Unit
  protected def markBranchReachable(uidBranchPoint: Int): Unit
  protected def doEndBranchPoint(uidBranchPoint: Int): Unit

  def whenEnabled(f: => Unit): Unit = log.whenEnabled(f)

  /**
    * indicates whether this member's close was already closed
    */
  private var closed: Boolean = false
  def isClosed: Boolean = closed

  /**
    * Most recent output of (get-info :all-statistics) from the underlying prover
    */
  private var lastStatistics: Map[String, String] = Map.empty

  // Maps macros to their body
  private var _macros = Map[App, Term]()

  def close(): Unit =
    synchronized {
      closed = true
    }

  def whenOpen(f: => Unit): Unit =
    synchronized {
      if (!isClosed) f else ()
    }

  var main: MemberRecord = _

  def openMemberScope(): Unit = {
    registerVariables(member)
    registerUnnamedResults()
    registerResultVariables()
    main = member match {
      case m: ast.Method => new MethodRecord(m, pcs)
      case p: ast.Predicate => new PredicateRecord(p, pcs)
      case f: ast.Function => new FunctionRecord(f, pcs)
      case _ => ???
    }

    openScope(main)
  }

  /**
    * Inserts the record as well as a corresponding open scope record into the log
    *
    * @param s non-null record
    * @return id with which closeScope should be called
    */
  @elidable(INFO)
  def openScope(s: DataRecord): Int = {
    s.id = log.freshUid()
    s match {
      // The state in which the body of the member starts is a logged state like the states after statements: the
      // chunks of its heap are recorded as the holders of their values, for the statement that opens the body.
      case begin: BeginRecord if begin.state != null =>
        whenEnabled { bodyStartNode.foreach(populateSnaps(begin.state, _, pathConditions(begin))) }
      case _ =>
    }
    // the record is formatted with the holders of snapshots on its own path
    snapsAtRecord(s.id) = (snaps, pathEnd)
    s match {
      // the body of the member starts
      case begin: BeginRecord if begin.value != null && begin.state != null =>
        ignoreInitialResults(begin.value, begin.state)
      // a statement was executed
      case after: AfterExecuteRecord if after.value != null && after.state != null && after.pcs != null =>
        registerSelfAssignment(after.value, after.state, after.pcs)
      case _ =>
    }
    s match {
      case begin: BeginRecord if begin.value != null => lastNode = begin.value
      case execute: ExecuteRecord if execute.value != null => lastNode = execute.value
      case after: AfterExecuteRecord if after.value != null => lastNode = after.value
      case _ =>
    }
    whenOpen { appendDataRecord(s) }
    insert(new OpenScopeRecord(s))
    s.id
  }

  /**
    * Appends a scoping record to the log unless it's referenced data record is ignored
    *
    * @param s                    non-null scoping record
    * @param ignoreBranchingStack true if the record should always be inserted in the root level
    * @return id of the scoping record
    */
  @elidable(INFO)
  private def insert(s: ScopingRecord, ignoreBranchingStack: Boolean = false): Int = {
    s.id = log.freshUid()
    s.timeMs = System.currentTimeMillis()
    whenOpen { appendScopingRecord(s, ignoreBranchingStack) }
    s.id
  }

  /**
    * Creates and appends a branching record to the log. Branching records do not cause scopes.
    * Use `switchToNextBranch` to change from the current to the next branch and `endBranchPoint` to conclude the
    * branch point after all branches were visited.
    *
    * @param possibleBranchesCount number of branches that this branch point has but are not necessarily all reachable
    * @param condition             branch condition
    * @return id of the branching record
    */
  @elidable(INFO)
  def insertBranchPoint(possibleBranchesCount: Int, condition: Option[Term] = None, conditionExp: Option[Exp] = None): Int = {
    val branchingRecord = new BranchingRecord(possibleBranchesCount, condition, conditionExp)
    branchingRecord.id = log.freshUid()
    whenOpen { appendBranchingRecord(branchingRecord) }
    // every branch starts from the holders of snapshots that are recorded so far
    snapsAtBranchPoint(branchingRecord.id) = (snaps, pathEnd)
    pathEnd = new PathEnd
    branchingRecord.id
  }

  @elidable(INFO)
  def switchToNextBranch(uidBranchPoint: Int): Unit = {
    whenEnabled { doSwitchToNextBranch(uidBranchPoint) }
    snapsAtBranchPoint.get(uidBranchPoint).foreach { case (atBranchPoint, _) =>
      // one branch is over: the next one does not see what it has recorded
      pathEnd.holders = snaps
      snapsOfEarlierBranches(uidBranchPoint) = snapsOfEarlierBranches.get(uidBranchPoint).fold(snaps)(snaps ++ _)
      snaps = atBranchPoint
      pathEnd = new PathEnd
    }
  }

  /**
    * Marks the current branch of a specific branch point as being reachable
    *
    * @param uidBranchPoint id of the branching record
    */
  @elidable(INFO)
  def markReachable(uidBranchPoint: Int): Unit = {
    whenEnabled { markBranchReachable(uidBranchPoint) }
  }

  @elidable(INFO)
  def endBranchPoint(uidBranchPoint: Int): Unit = {
    whenEnabled { doEndBranchPoint(uidBranchPoint) }
    snapsAtBranchPoint.remove(uidBranchPoint).foreach { case (_, enclosing) =>
      pathEnd.holders = snaps
      // Only branches that are joined are continued after their branch point: by what any of them has recorded.
      snapsOfEarlierBranches.remove(uidBranchPoint).foreach(earlier => snaps = snaps ++ earlier)
      pathEnd = enclosing
    }
  }

  /**
    * Ends the scope of a specific data record by inserting a corresponding close scope record into the log
    *
    * @param n id of the data record
    */
  @elidable(INFO)
  def closeScope(n: Int): Unit = {
    val closeRecord = new CloseScopeRecord(n)
    insert(closeRecord)
  }

  /**
    * Ends the scope of the member (i.e. main) by inserting a corresponding close scope record into the log
    */
  def closeMemberScope(): Unit = {
    val closeRecord = new CloseScopeRecord(main.id)
    // always insert this close scope record on the root log instead of at the correct place depending on branching stack:
    insert(closeRecord, ignoreBranchingStack = true)
  }

  /** Record the last prover query that failed.
    *
    * This is used to record failed SMT queries, that ultimately led Silicon
    * to a verification failure. Whenever a new SMT query is successful, then
    * the currently recorded one is supposed to be discarded (via the
    * discardSMTQuery method), because it did not cause a failure.
    *
    * @param query The query to be recorded.
    */
  @elidable(INFO)
  def setSMTQuery(query: Term): Unit = {
    if (main != null) {
      main.lastFailedProverQuery = Some(query)
    }
  }

  /** Discard the currently recorded SMT query.
    *
    * This is supposed to be called when we know the recorded SMT query cannot
    * have been the reason for a verification failure (e.g. a new query has
    * been performed afterwards).
    */
  @elidable(INFO)
  def discardSMTQuery(): Unit = {
    if (main != null) {
      main.lastFailedProverQuery = None
    }
  }

  /**
    * Calculates the diff between the current and last statistics query.
    * The difference is calculated if value can be converted to an int or double
    *
    * @return map with the current statistics, and the differences (only containing values that could be converted)
    *         and keys with appended "-delta"
    */
  def deltaStatistics(currentStatistics: Map[String, String]): Map[String, String] = {
    val deltaStatistics = currentStatistics map getDelta filter { case (_, value) => value.nonEmpty } map {
      case (key, Some(value)) => (key + "-delta", value)
      case other => sys.error(s"Unexpected result pair $other")
    }
    whenEnabled { lastStatistics = lastStatistics ++ currentStatistics }
    currentStatistics ++ deltaStatistics
  }

  private def getDelta(pair: (String, String)): (String, Option[String]) = {
    val delta =
      Try { (pair._2.toInt - lastStatistics(pair._1).toInt).toString } orElse
      Try { (pair._2.toDouble - lastStatistics(pair._1).toDouble).toString }

    pair._1 -> delta.toOption
  }

  def macros(): Map[App, Term] = _macros

  @elidable(INFO)
  def addMacro(m: App, body: Term): Unit = whenEnabled {
    _macros = _macros + (m -> body)
  }

  // Alethiometer debugger has the following further restrictions
  // - Parameters to methods cannot be re-assigned
  // - Method calls must occur in a separate assignment statement

  // TrieMaps are thread-safe
  // Fresh Vars starting with $t are globally unique
  /** For each snapshot, the chunk that first held it on a path, and the node after which it did. A snapshot is the
    * value of what a chunk holds, not the identity of the chunk: different chunks hold the same value on different
    * paths, e.g. after the same predicate instance is unfolded through different variables. The snapshots are in
    * the order in which they were recorded, i.e. in which the chunks came to hold them on the path. */
  type SnapHolders = immutable.VectorMap[Term, (BasicChunk, ast.Node)]

  /** The holders on one path: during the symbolic execution, the path that is being executed (the map is saved and
    * restored at branch points, which is not thread-safe, like the branches of the log itself); while a record is
    * formatted, the path of that record up to it. */
  var snaps: SnapHolders = immutable.VectorMap.empty
  /** While a record is formatted: the holders that are recorded on its path after it. A path condition can mention
    * a value before a chunk holds it, e.g. the value of a field in a predicate instance that is unfolded later. */
  private var laterSnaps: SnapHolders = immutable.VectorMap.empty
  /** What is recorded when a stretch of a path between two branch events is over; it is set when the stretch ends. */
  private final class PathEnd { var holders: SnapHolders = immutable.VectorMap.empty }
  private var pathEnd = new PathEnd
  /** `snaps` and `pathEnd` when a branch point was inserted: each of its branches starts from these holders. */
  private val snapsAtBranchPoint = mutable.Map[Int, (SnapHolders, PathEnd)]()
  /** What the branches of a branch point that are over have recorded (an earlier branch wins). */
  private val snapsOfEarlierBranches = mutable.Map[Int, SnapHolders]()
  /** `snaps` and `pathEnd` when a record was logged, by the id of the record. */
  private val snapsAtRecord = mutable.Map[Int, (SnapHolders, PathEnd)]()

  /** The chunk that first held the snapshot `snap` on the path that is executed or formatted, and the node after
    * which it did. */
  private def firstHolder(snap: Term): Option[(BasicChunk, ast.Node)] = snaps.get(snap).orElse(laterSnaps.get(snap))

  /** The chunks that an `unfolding` expression unfolded an instance of a predicate into ([[recordUnfolding]]), with
    * the instance. Such a chunk is not a chunk of the state after a statement: it only exists while the expression
    * is evaluated, but the path conditions keep what the body of the predicate says about the value that it holds.
    * The chunks are told by their identity: an equal chunk can be in a state of another path, where an `unfold`
    * statement unfolded the instance. */
  /** The first chunk of a quantified field that held a field value function, i.e. the values of the field at the
    * locations that the chunk is for ([[recordQuantifiedChunk]]). Silicon reads the field from this function where
    * the field has a single chunk, and a chunk that it takes permission from keeps its function: the chunk that
    * held the function first is the one for the most locations. */
  private val valueMapHolders = TrieMap[Term, QuantifiedFieldChunk]()
  /** The node after which a chunk of a quantified field was first held on the symbolic execution, and the number
    * of the record, which orders the records. */
  private val quantifiedChunkFirstHeld = TrieMap[QuantifiedFieldChunk, (ast.Node, Int)]()
  private val quantifiedChunkRecords = new AtomicInteger()
  /** The chunks of a quantified field that a field value function summarises ([[recordSummary]]): Silicon reads a
    * field that has several chunks from such a function. */
  private val summaries = TrieMap[Term, Seq[QuantifiedFieldChunk]]()
  /** The values that Silicon stored at a single location of a quantified field, e.g. by an assignment
    * ([[recordSingletonValue]]), with the field, the field value function of the location's chunk, and the location. */
  private val singletonValues = TrieMap[Term, (String, Term, Term)]()
  private val unfoldedFrom =
    java.util.Collections.synchronizedMap(new java.util.IdentityHashMap[BasicChunk, BasicChunk]())
  /** The node that the symbolic execution has reached: the statement that is executed, or the one that was executed
    * last, and the member before its first statement. */
  private var lastNode: ast.Node = member
  val freshTerms: mutable.Map[Term, Term] = TrieMap[Term, Term]()
  val varAssignedAfterNode: mutable.Map[Term, ast.Node] = TrieMap[Term, ast.Node]()
  val termsToIgnore: mutable.Set[Term] = mutable.Set[Term]()
  val auxiliaryAssigns: mutable.Map[Integer, mutable.Set[String]] = TrieMap[Integer, mutable.Set[String]]()
  // Maps function and domain-function App(...) terms to their source nodes.
  val functionApps: mutable.Map[Term, ast.Node] = TrieMap[Term, ast.Node]()
  // Names belong to bindings: several variables may denote the same symbolic term.
  val variableNames: mutable.Map[String, String] = TrieMap[String, String]()
  /** The types of the source of the variables that a front end reports ([[SymbExLogger.sourceTypeFinder]]), by the
    * encoded names of the variables. */
  private val variableTypes = TrieMap[String, String]()
  /** The types of the source of the empty collections that were evaluated, by the sorts of the collections: what the
    * front end reports for the nodes that they are evaluated from ([[SymbExLogger.sourceTypeFinder]]), `None` for a
    * node that it reports no type for. A term does not say which node it comes from: the empty sequence of integers
    * is one term, whatever type of integers the source gives its elements. */
  private val emptyCollectionTypes = TrieMap[(Sort, Option[String]), Unit]()
  /** The same for the sequences with elements that were evaluated, e.g. `seq[int32]{x}`. A sequence with elements is
    * a term of its own (`SeqSingleton`, and one appended for each further element), so the types of empty
    * collections do not make its type ambiguous, nor the other way round. */
  private val sequenceLiteralTypes = TrieMap[(Sort, Option[String]), Unit]()
  // What the results of the member that have no name in the source are called, by their encoded names
  // (registerUnnamedResults).
  private val unnamedResults = TrieMap[String, String]()
  // The encoded names of the variables that have the address of the source variable that they are named after,
  // and not its value (VariableRole.Address).
  private val addressVariables = TrieMap[String, Unit]()
  // A dynamic predicate may represent several source predicates. Keep all observed
  // names for an instance so that formatting never picks an arbitrary alias.
  private val predicateNames = TrieMap[(String, Seq[Term]), TrieMap[SourceMember, Unit]]()
  // while loops are uniquely identified by their invariants, this is needed
  // to find the position of the while loops for displaying the state when
  // entering and leaving the loop.
  val whileLoops: mutable.Map[ast.Exp, ast.Stmt] = TrieMap[ast.Exp, ast.Stmt]()

  /** A result of a call: the call, the values of its arguments, and which of the results of the call it is. */
  private case class CallResult(call: ast.MethodCall, arguments: Seq[Term], index: Int)

  // The results of calls. Silicon makes up a value for each result of a call, under the name of the callee's result
  // parameter, which is not a variable of this logger's member.
  private val callResults = TrieMap[Term, CallResult]()
  // The names of the results that no variable or field holds (formatUnheldResult): a result keeps its name.
  private val unheldResultNames = TrieMap[Term, String]()

  def registerCallResult(result: Term, call: ast.MethodCall, arguments: Seq[Term], index: Int): Unit = whenEnabled {
    callResults.update(result, CallResult(call, arguments, index))
  }

  /** A copy of a value that leaves the variable of the source that has the value as it is: the value that the
    * executor made up for the copy, and the path condition that defines it as the value that was copied. */
  private case class Copy(value: Term, definition: Term)

  // The copies of values that leave their variable of the source as it is, by the value that was copied: of a
  // parameter into the variable of the body that the source assigns in its place (registerParameterCopy), and of a
  // variable to itself (registerSelfAssignment). A value can be copied on several paths.
  private val copies = TrieMap[Term, Vector[Copy]]()

  /** Records that `value` was copied to `copy`, which the path conditions define as `value` from then on. */
  private def registerCopy(value: Term, copy: Term): Unit =
    // Without a value of its own, the copy cannot be told from what was copied.
    if (copy != value) {
      val recorded = Copy(copy, BuiltinEquals(copy, value))
      copies.updateWith(value) { known =>
        Some(known.fold(Vector(recorded))(all => if (all.contains(recorded)) all else all :+ recorded))
      }
    }

  /** What the chunk of `field` for `receiver` holds in the heap of `state`, if the heap has one. */
  private def fieldValue(state: State, field: ast.Field, receiver: Term): Option[Term] =
    state.h.values.collectFirst {
      case chunk: BasicChunk
          if chunk.resourceID == FieldID && chunk.id.name == field.name && chunk.args == Seq(receiver) =>
        chunk.snap
    }
  // The encoded names of the variables of the body that the source assigns in place of the member's results
  // (registerResultVariables).
  private val resultVariables = TrieMap[String, Unit]()

  /** Whether the variables with these encoded names are different variables of the Viper program that stand for
    * the same variable of the source. */
  private def haveSameSourceName(first: String, second: String): Boolean =
    first != second && variableNames.get(first).exists(variableNames.get(second).contains)

  /** A front end can encode a parameter of the source as two variables: the parameter of the Viper member, which is
    * never assigned, and a variable of the body that starts as a copy of it and that the source assigns in its
    * place. E.g. Gobra encodes `func f(x int)` as `method f(x_V0: Int) { var x_V0_CN0: Int; x_V0_CN0 := x_V0; ... }`,
    * and copies with `x_V0_CN0.f := x_V0` if the source takes the address of `x` ([[VariableRole.Address]]). Both
    * variables have the name of the source variable, which stands for what the variable of the body has: the
    * parameter only has what the source variable had when the body started.
    *
    * If `node` is such a copy and `state` the state after it, what the variable of the body got is recorded for the
    * value of the parameter, which is then printed as that value ([[copyOf]]): like every value, by the name of
    * the variable as long as the variable has it, and by a name of its own once the variable is assigned
    * ([[toVarWithPosition]]), which the line of the parameter defines, because the copy has its position. */
  private def registerParameterCopy(state: State, node: ast.Node): Unit = {
    def isParameter(variable: ast.LocalVar): Boolean = member match {
      case method: ast.Method => method.formalArgs.exists(_.name == variable.name)
      case _ => false
    }
    def valueOf(variable: ast.LocalVar): Option[Term] = state.g.values.get(variable).map(_._1)
    node match {
      case ast.LocalVarAssign(copy, parameter: ast.LocalVar)
          if isParameter(parameter) && haveSameSourceName(copy.name, parameter.name) =>
        for (value <- valueOf(parameter); entryValue <- valueOf(copy)) registerCopy(value, entryValue)
      case ast.FieldAssign(ast.FieldAccess(copy: ast.LocalVar, field), parameter: ast.LocalVar)
          if isParameter(parameter) && addressVariables.contains(copy.name) &&
            haveSameSourceName(copy.name, parameter.name) =>
        for {
          value <- valueOf(parameter)
          address <- valueOf(copy)
          // what the source variable holds after the copy
          entryValue <- fieldValue(state, field, address)
        } registerCopy(value, entryValue)
      case _ =>
    }
  }

  /** An assignment of a variable to itself leaves the variable as it is, but the executor makes up a value for every
    * variable that it assigns, which the path conditions define as the value of the right-hand side. E.g. Gobra
    * encodes `return res` for a result with a name as `res_V0_CN1 := res_V0_CN1` before it jumps to the end of the
    * body, and as `res_V0_CN1.f := res_V0_CN1.f` if the variable is in the heap ([[VariableRole.Address]]).
    *
    * If `statement` is such an assignment, and `state` and `pcs` are the state and the path conditions after it, the
    * value that the variable had is recorded as copied to the value that it has now. It is then printed as that
    * value ([[copyOf]]), and not as a value that the variable had earlier. */
  private def registerSelfAssignment(statement: ast.Stmt, state: State, pcs: InsertionOrderedSet[Term]): Unit = {
    // `assigned` is what the executor made up for this assignment: the path conditions define it as what was read
    def register(assigned: Term): Unit =
      pcs.collectFirst { case BuiltinEquals(`assigned`, read) => read }.foreach(registerCopy(_, assigned))
    statement match {
      case ast.LocalVarAssign(variable, read: ast.LocalVar) if read.name == variable.name =>
        state.g.values.get(variable).foreach { case (assigned, _) => register(assigned) }
      case ast.FieldAssign(ast.FieldAccess(variable: ast.LocalVar, field), ast.FieldAccess(read: ast.LocalVar, readField))
          if read.name == variable.name && readField.name == field.name =>
        for ((address, _) <- state.g.values.get(variable); assigned <- fieldValue(state, field, address))
          register(assigned)
      case _ =>
    }
  }

  /** If `term` is a value that was copied in a way that leaves its variable of the source as it is ([[copies]]):
    * the value that this variable got, through further such copies. Only in a state after the copy, i.e. one whose
    * path conditions `pcs` define that value: before it, only what was copied has the value of the source variable.
    *
    * What was copied is printed as this value, so that the name of the source variable always stands for the value
    * that the last copy made up: a parameter of the member is printed as what the variable of the body has that
    * the source assigns in its place, and a variable that is assigned to itself has one value before and after. */
  private def copyOf(term: Term, pcs: InsertionOrderedSet[Term]): Option[Term] = {
    def next(value: Term): Option[Term] =
      copies.get(value).flatMap(_.collectFirst { case Copy(copy, definition) if pcs.contains(definition) => copy })
    @tailrec
    def last(value: Term): Term = next(value) match {
      case Some(copy) => last(copy)
      case None => value
    }
    if (copies.isEmpty) None else next(term).map(last)
  }

  /** A front end can encode a result of the source as two variables as well: the result of the Viper member, and a
    * variable of the body that the source assigns in its place and from which the result is assigned where the body
    * returns. E.g. Gobra ends the body of `func f() (res int)` with `res_V0 := res_V0_CN1`, and with
    * `res_V0 := res_V0_CN1.f` if the source takes the address of `res`. These variables of the body are registered
    * here ([[resultVariables]]). */
  private def registerResultVariables(): Unit = member match {
    case method: ast.Method =>
      val results = method.formalReturns.map(_.name).toSet
      def register(result: ast.LocalVar, copy: ast.LocalVar): Unit =
        if (results(result.name) && haveSameSourceName(copy.name, result.name)) resultVariables.update(copy.name, ())
      method.body.foreach(_.visit {
        case ast.LocalVarAssign(result, copy: ast.LocalVar) => register(result, copy)
        case ast.LocalVarAssign(result, ast.FieldAccess(copy: ast.LocalVar, _)) => register(result, copy)
      })
    case _ =>
  }

  /** What the results of the member have when its body starts, in `state`, is ignored like what a variable has when
    * it is declared ([[ignoreTerm]]): the body has not assigned them. A front end may give them a value all the
    * same, as Gobra does with the zero value of their type, which is then the value of no variable of the source if
    * the source assigns a variable of the body in place of the result ([[registerResultVariables]]). */
  private def ignoreInitialResults(method: ast.Method, state: State): Unit =
    method.formalReturns.foreach { result =>
      state.g.values.get(result.localVar).foreach { case (value, _) => termsToIgnore += value }
    }

  def ignoreTerm(term: Term): Unit = term match {
    // What a variable has when it is declared is ignored, because its first assignment replaces it. A variable
    // with the address of a source variable is never assigned: it has that address from its declaration on.
    case Var(SuffixedIdentifier(prefix, _, _), _, _) if addressVariables.contains(prefix.name) =>
    // What a variable has that the source assigns in place of a result is what the result has in the source until
    // its first assignment, e.g. the zero value of a named result in Go.
    case Var(SuffixedIdentifier(prefix, _, _), _, _) if resultVariables.contains(prefix.name) =>
    case _ => termsToIgnore += term
  }

  def registerVariable(node: ast.Node): Unit = whenEnabled {
    val encodedName = node match {
      case decl: ast.LocalVarDecl => Some(decl.name)
      case local: ast.AbstractLocalVar => Some(local.name)
      case _ => None
    }
    encodedName.foreach(encoded => registerVariable(node, encoded))
  }

  def registerVariable(node: ast.Node, encodedName: String): Unit = whenEnabled {
    for {
      finder <- SymbExLogger.sourceNameFinder
      sourceName <- finder(node)
    } variableNames.update(encodedName, sourceName)
    for {
      finder <- SymbExLogger.sourceTypeFinder
      sourceType <- finder(node, member)
    } variableTypes.update(encodedName, sourceType)
    if (SymbExLogger.variableRole.flatMap(_(node)).contains(VariableRole.Address)) {
      addressVariables.update(encodedName, ())
    }
  }

  /** Records the type of the source of the empty collection `collection` that `node` is evaluated to. */
  def registerEmptyCollection(node: ast.Node, collection: Term): Unit = whenEnabled {
    emptyCollectionTypes.update((collection.sort, SymbExLogger.sourceTypeFinder.flatMap(_(node, member))), ())
  }

  /** Records the type of the source of the sequence with elements `sequence` that `node` is evaluated to. */
  def registerSequenceLiteral(node: ast.Node, sequence: Term): Unit = whenEnabled {
    sequenceLiteralTypes.update((sequence.sort, SymbExLogger.sourceTypeFinder.flatMap(_(node, member))), ())
  }

  def registerVariables(node: ast.Node): Unit = whenEnabled {
    if (SymbExLogger.sourceNameFinder.nonEmpty || SymbExLogger.variableRole.nonEmpty) {
      node.visit {
        case decl: ast.LocalVarDecl => registerVariable(decl)
        case local: ast.AbstractLocalVar => registerVariable(local)
      }
    }
  }

  def variableName(encodedName: String): String =
    variableNames.get(encodedName).orElse(unnamedResults.get(encodedName)).getOrElse(encodedName)

  /** A result that the source does not name is not a variable of the source: e.g. Gobra encodes the result of
    * `func f() int` as the result `P0_PO0` of the Viper method, which a `return` assigns. It is called `result`, as
    * specification languages call the result of a function, or `result0`, `result1`, ... by its index if there are
    * several results. */
  private def unnamedResultName(index: Int, results: Int): String =
    if (results == 1) "result" else "result" + index

  /** Gives the results of the member that have no name in the source a name ([[unnamedResultName]]), if a front
    * end names the variables of the source at all. `_` is appended to a name that a variable of the member has in
    * the source, so that it is the name of the result alone. */
  private def registerUnnamedResults(): Unit = member match {
    case method: ast.Method if SymbExLogger.sourceNameFinder.nonEmpty =>
      val sourceNames = variableNames.values.toSet
      method.formalReturns.zipWithIndex.foreach { case (result, index) =>
        if (!variableNames.contains(result.name)) {
          val name = Iterator.iterate(unnamedResultName(index, method.formalReturns.size))(_ + "_")
            .find(!sourceNames(_)).get
          unnamedResults.update(result.name, name)
        }
      }
    case _ =>
  }

  /** What the result parameter with the given encoded name is called, of which the call `call` returns the result
    * with the given index: its name in the source, or what a result without one is called. */
  private def calleeResultName(encodedName: String, call: ast.MethodCall, index: Int): String =
    variableNames.getOrElse(encodedName,
      if (SymbExLogger.sourceNameFinder.isEmpty) encodedName else unnamedResultName(index, call.targets.size))

  /** What the variable with the given encoded name has, as an expression of the source: the value of the source
    * variable that it is named after, `x`, or its address, `&x` ([[VariableRole.Address]]). */
  private def variableExpression(encodedName: String): String =
    if (addressVariables.contains(encodedName)) addressOf(variableName(encodedName)) else variableName(encodedName)

  /** A pointer to the location that is printed as `location`. */
  private def addressOf(location: String): String = "&" + location

  /** The location that the pointer printed as `pointer` points to: `x` for `&x`, and `*p` otherwise. What
    * [[formatTerm]] prints for a pointer is an operand of `*`: a name, a selector, a call, a dereference, or an
    * expression in parentheses. */
  private def targetOf(pointer: String): String =
    if (pointer.startsWith("&")) pointer.substring(1) else "*" + pointer

  /** A pointer to the location that is printed as `location`, as short as it can be written: `p` for `*p`, and
    * `&location` otherwise. A location only starts with `*` if it is the target of the pointer that follows
    * ([[targetOf]]): a field that is selected from such a target has it in parentheses ([[selectedFrom]]). */
  private def pointerTo(location: String): String =
    if (location.startsWith("*")) location.substring(1) else addressOf(location)

  /** What is printed as `operand`, as the operand of a selector, i.e. what a field or a member with a receiver is
    * selected from. For a pointer, this is the struct that it points to: `x` for `&x`, and the pointer itself
    * otherwise, because a field of `*p` is selected as `p.f`, and a member of a pointer from what the pointer points
    * to if that has an address. A selector binds tighter than a unary operator, so an operand that starts with one
    * is put in parentheses: `(*q).f`. */
  private def selectedFrom(operand: String): String =
    if (operand.startsWith("&")) operand.substring(1)
    else if (operand.headOption.exists("*-+!^".contains(_))) "(" + operand + ")"
    else operand

  /** How the source of this logger's member applies the predicate or function that `node` declares or applies, if
    * it has a name there ([[SymbExLogger.sourceNameInMember]]). */
  private def sourceMember(node: ast.Node): Option[SourceMember] =
    SymbExLogger.sourceNameInMember.fold(SymbExLogger.sourceName(node))(_(node, member))
      .map(SourceMember(_, SymbExLogger.hasReceiver.exists(_(node))))

  /** `member` applied to `arguments` as in the source: `name(arguments)`, or `receiver.name(arguments)` if the
    * first argument is the receiver. */
  private def formatApplication(member: SourceMember, arguments: Seq[Term], state: State, pcs: InsertionOrderedSet[Term])
                               : String = arguments match {
    case receiver +: others if member.hasReceiver =>
      selectedFrom(formatTerm(receiver, state, pcs)) + "." + member.name +
        others.map(formatTerm(_, state, pcs)).mkString("(", ", ", ")")
    case _ => member.name + arguments.map(formatTerm(_, state, pcs)).mkString("(", ", ", ")")
  }

  /** A value of the source in a value of an interface type. Gobra encodes it as the pair of the value, in a box,
    * and the type of the value: `tuple2(box_Poly(value), type)` (InterfaceEncoding: R[ toInterface(e: T) ] ->
    * tuple2([e], TYPE(T))). The source has no syntax for the pair: it converts the value to the interface type
    * where one is expected, so the pair is printed as the value. E.g. the receiver of a predicate that implements a
    * predicate of an interface is such a pair, because the two are one predicate in the encoding.
    *
    * Matches the box, the value and the type. */
  private object InterfaceValue {
    def unapply(term: Term): Option[(Term, Term, Term)] = term match {
      case App(DomainFun(pair, _, _), Seq(boxed @ App(DomainFun(box, _, _), Seq(value)), dynamicType))
          if pair.name.startsWith("tuple2[") && box.name.startsWith("box_Poly[") =>
        Some((boxed, value, dynamicType))
      case _ => None
    }
  }

  /** What a value `v` of an interface type ([[InterfaceValue]]) holds, unboxed to a type that it can have:
    * `unbox(get0of2(v))`, which Gobra takes for a type assertion (InterfaceEncoding: VALUE_OF). Matches `v`. */
  private object Unboxed {
    def unapply(term: Term): Option[Term] = term match {
      case App(DomainFun(unbox, _, _), Seq(App(DomainFun(first, _, _), Seq(value))))
          if unbox.name.startsWith("unbox_Poly[") && first.name.startsWith("get0of2[") =>
        Some(value)
      case _ => None
    }
  }

  /** The dynamic type of a value `v` of an interface type ([[InterfaceValue]]): the second part of its pair,
    * `get1of2(v)`, which only an interface value has of the sort of encoded types (InterfaceEncoding: TYPE_OF).
    * Matches `v`. */
  private object DynamicTypeOf {
    def unapply(term: Term): Option[Term] = term match {
      case App(DomainFun(part, _, _), Seq(value)) if part.name == "get1of2[Types]" => Some(value)
      case _ => None
    }
  }

  /** A field of a struct value that the heap does not hold: Gobra encodes such a value as the tuple of the values
    * of its fields, `tupleN(fields)`, and its field with index I as `getIofN(value)` (StructEncoding). Matches I and
    * `value`. */
  private object TupleField {
    private val Getter = """get(\d+)of\d+\[.*""".r
    def unapply(term: Term): Option[(Int, Term)] = term match {
      case App(DomainFun(id, _, _), Seq(value)) =>
        id.name match {
          case Getter(index) => Some((index.toInt, value))
          case _ => None
        }
      case _ => None
    }
  }

  private val TuplePattern = """tuple\d+\[.*""".r

  /** The values of the fields of the struct value `value` ([[TupleField]]), if it is built from them: `value` is
    * the tuple, or a temporary of the encoding that the path conditions define as it ([[withoutTemporaries]]). */
  private def tupleFields(value: Term, pcs: InsertionOrderedSet[Term]): Option[Seq[Term]] =
    withoutTemporaries(value, pcs) match {
      case App(DomainFun(id, _, _), fields) if TuplePattern.matches(id.name) => Some(fields)
      // a field that is a struct value itself
      case TupleField(index, struct) => tupleFields(struct, pcs).flatMap(_.lift(index)).flatMap(tupleFields(_, pcs))
      case _ => None
    }

  /** What the path conditions define `term` as, if it is a temporary of the encoding ([[definitionOfTemporary]])
    * with an address that no variable of the program has: the address of a field, or of a variable that the program
    * has as a function ([[variableRoleOf]]). Gobra copies the address of a struct before it accesses the fields of
    * the struct: the address of a field that is a struct (`fn$$1 := ShStructget0of2(fn$$0)`), and the address of a
    * global variable (`fn$$0 := c_G()`). The definition can have further temporaries: it is not returned without
    * them ([[withoutTemporaries]]), because the names of the source belong to the applications that the program has,
    * e.g. the name of a field to `ShStructget0of2(fn$$0)`. */
  private def addressOfTemporary(term: Term, state: State, pcs: InsertionOrderedSet[Term]): Option[Term] =
    definitionOfTemporary(term, pcs).filter { _ =>
      val address = withoutTemporaries(term, pcs)
      isFieldAddress(address) || variableRoleOf(address, state).contains(VariableRole.Address)
    }

  /** An application of a domain function by its encoded name, e.g. to show both parts of an [[InterfaceValue]]. */
  private def formatEncodedApplication(term: Term, state: State, pcs: InsertionOrderedSet[Term]): String = term match {
    case App(function, args) => function.id.name + args.map(formatTerm(_, state, pcs)).mkString("(", ", ", ")")
    case _ => formatTerm(term, state, pcs)
  }

  /** The operands of a comparison. Two interface values that hold values of different types are different, also
    * if the values are printed alike: they keep their encoding, which shows the types. */
  private def formatCompared(p0: Term, p1: Term, state: State, pcs: InsertionOrderedSet[Term]): (String, String) =
    (p0, p1) match {
      case (InterfaceValue(_, _, type0), InterfaceValue(_, _, type1)) if type0 != type1 =>
        (formatEncodedApplication(p0, state, pcs), formatEncodedApplication(p1, state, pcs))
      case _ => (formatTerm(p0, state, pcs), formatTerm(p1, state, pcs))
    }

  def registerPredicateAccess(access: ast.PredicateAccess, args: Seq[Term]): Unit = whenEnabled {
    sourceMember(access).foreach { member =>
      predicateNames.getOrElseUpdate((access.predicateName, args), TrieMap.empty[SourceMember, Unit])
        .update(member, ())
    }
  }

  /** How the source applies the predicate of `chunk`: as the accesses of this instance do, if they agree, and
    * otherwise as its declaration says. A predicate without a name in the source keeps its encoded name. */
  private def predicateMember(chunk: BasicChunk, state: State): SourceMember = {
    val accessed = predicateNames.get((chunk.id.name, chunk.args)).map(_.keySet.toSet)
    accessed.filter(_.size == 1).map(_.head)
      .orElse(state.program.findPredicateOptionally(chunk.id.name).flatMap(sourceMember))
      .getOrElse(SourceMember(chunk.id.name, hasReceiver = false))
  }

  def toVarWithPosition(originalExpr: String, node: ast.Node): String =
    nameAtPosition(originalExpr, node)(_ + " = " + originalExpr)

  /** A name for a value: `text` as an identifier, with the position of `node`. What `definition` gives for the name
    * is recorded as a statement for the line of `node`: it defines the name. */
  private def nameAtPosition(text: String, node: ast.Node)(definition: String => String): String = {
    val sanitizedName = text.replaceAll("""[^\p{L}\p{Nd}_]|^\p{Nd}""", "と")
    val pos = node.asInstanceOf[ast.Positioned].pos
    pos match {
      case translatedPos: TranslatedPosition =>
        val newName = sanitizedName + "_" + translatedPos.line.toString + "_" + translatedPos.column.toString
        // a line has no statements until a name is first defined at it; they are kept in the order they were added
        auxiliaryAssigns.getOrElseUpdate(translatedPos.line, mutable.LinkedHashSet[String]()) += definition(newName)
        newName
      case _ =>
        sanitizedName
    }
  }

  /** The result of a call that no variable or field holds, e.g. of the call in `g(f(x))`: it has a name after the
    * call, which the line of the call defines as the result, `name = f(x)`. A call with several results has a name
    * for each of them, after the call and the callee's result parameter ([[calleeResultName]]; `resultParameter` is
    * its encoded name), and the definition has `_` for the other results: `_, name = f(x)`. A result keeps the name
    * that it first got, also when the arguments of the call are printed in another way later. None if `result` is
    * not the result of a call, or of a callee without a name in the source. */
  private def formatUnheldResult(result: Term, resultParameter: String, state: State, pcs: InsertionOrderedSet[Term])
                                : Option[String] =
    callResults.get(result).flatMap { case CallResult(call, arguments, index) =>
      unheldResultNames.get(result).orElse {
        sourceMember(call).map { callee =>
          val application = formatApplication(callee, arguments, state, pcs)
          val name =
            if (call.targets.size <= 1) toVarWithPosition(application, call)
            else nameAtPosition(application + " " + calleeResultName(resultParameter, call, index), call) { name =>
              call.targets.indices.map(i => if (i == index) name else "_").mkString(", ") + " = " + application
            }
          unheldResultNames.update(result, name)
          name
        }
      }
    }

  def formatQVar(v: Var): String =
    v match {
      case Var(SuffixedIdentifier(prefix, _, _), _, _) => boundVariableName(prefix.name) + " " + boundVariableType(v)
      case _ => boundVariableName(v.id.name) + " " + boundVariableType(v)
    }

  /** The type of a variable that a quantifier binds, as the source writes it: the type that the front end reports
    * for its declaration ([[SymbExLogger.sourceTypeFinder]]), or else the type of Gobra for its sort
    * ([[sourceType]]), e.g. for a variable of a quantifier that the encoding adds. */
  private def boundVariableType(variable: Var): String = {
    val encodedName = variable.id match {
      case SuffixedIdentifier(prefix, _, _) => prefix.name
      case identifier => identifier.name
    }
    variableTypes.getOrElse(encodedName, sourceType(variable.sort))
  }

  /** The type of Gobra for a sort of Silicon: `int` for integers, which Gobra encodes as integers of any size,
    * `bool`, `perm`, and the ghost collections `seq[T]`, `set[T]`, `mset[T]` and `dict[K]V`. Other sorts, e.g. of
    * domains or references, which are not one type of the source, as their name in Silicon. */
  private def sourceType(sort: Sort): String = sort match {
    case sorts.Int => "int"
    case sorts.Bool => "bool"
    case sorts.Perm => "perm"
    case sorts.Seq(elements) => "seq[" + sourceType(elements) + "]"
    case sorts.Set(elements) => "set[" + sourceType(elements) + "]"
    case sorts.Multiset(elements) => "mset[" + sourceType(elements) + "]"
    case sorts.Map(keys, values) => "dict[" + sourceType(keys) + "]" + sourceType(values)
    case _ => sort.toString
  }

  /** The type of an empty collection of sort `sort`: the type of the source if all empty collections of that sort
    * that were evaluated have the same one, e.g. `seq[int32]`, and otherwise the type of Gobra for the sort
    * ([[sourceType]]). */
  private def emptyCollectionType(sort: Sort): String = literalType(sort, emptyCollectionTypes)

  /** The type of a sequence with elements of sort `sort`, e.g. `seq[int32]` for `seq[int32]{x}`: decided as for an
    * empty collection ([[emptyCollectionType]]), by the sequences with elements that were evaluated. */
  private def sequenceLiteralType(sort: Sort): String = literalType(sort, sequenceLiteralTypes)

  /** The type of the source that the literals of sort `sort` that were evaluated have, if `types` has one type for
    * them, else the type of Gobra for the sort ([[sourceType]]). */
  private def literalType(sort: Sort, types: TrieMap[(Sort, Option[String]), Unit]): String =
    types.keys.collect { case (`sort`, written) => written }.toSeq match {
      case Seq(Some(written)) => written
      case _ => sourceType(sort)
    }

  /** The name of a variable that a quantifier binds. A temporary of the encoding ([[SymbExLogger.isTemporaryName]])
    * keeps its encoded name: the front end names it after the node of the source that it was generated for, e.g.
    * Gobra a quantifier over the indices of an array `a` after `a`, which would print `forall a :: ... a[a]`. Such
    * a quantifier is the encoding's and not the source's, and the path conditions with it are left out. */
  private def boundVariableName(encodedName: String): String =
    if (SymbExLogger.isTemporaryName(encodedName)) encodedName else variableName(encodedName)

  // the numbers of the placeholders for the variables that quantifiers bind ([[boundPlaceholders]])
  private val boundPlaceholderNumbers = new AtomicInteger(900000)

  /** Placeholders for the variables that a quantifier binds, while the quantifier is printed: temporaries of the
    * encoding, which are printed as they are named ([[boundVariableName]]), each with a name that nothing else has,
    * also not the placeholders of a quantifier that is printed inside or around this one. */
  private def boundPlaceholders(variables: Seq[Var]): Seq[Var] =
    variables.map(variable => Var(SimpleIdentifier("fn$$" + boundPlaceholderNumbers.getAndIncrement()), variable.sort, false))

  /** `text`, which a quantifier that binds `variables` has as its body, with them written as `placeholders`, with
    * names for the variables: the name that `preferred` gives a variable, or that name with a number appended if
    * the text has the name for something else, or an earlier variable of the quantifier has it, so that no name in
    * the quantifier stands for two things. Returns the declarations of the variables, `name Sort`, and the text with
    * their names. */
  private def namedBoundVariables(text: String, variables: Seq[Var], placeholders: Seq[Var], preferred: Var => String)
                                 : (Seq[String], String) = {
    val taken = mutable.Set[String]() ++= identifier.findAllIn(text)
    val names = variables.map { variable =>
      val name = preferred(variable)
      val unique = (Iterator.single(name) ++ Iterator.from(0).map(name + _)).find(!taken.contains(_)).get
      taken += unique
      unique
    }
    val named = placeholders.zip(names).foldLeft(text) { case (written, (placeholder, name)) =>
      written.replaceAll(java.util.regex.Pattern.quote(placeholder.id.name) + "(?!\\d)",
        java.util.regex.Matcher.quoteReplacement(name))
    }
    (names.zip(variables).map { case (name, variable) => name + " " + boundVariableType(variable) }, named)
  }

  /** Gobra's encoding assigns through temporary variables that do not occur in the source program
    * ([[SymbExLogger.isFreshNameVar]], [[SymbExLogger.isBigNVar]]), e.g. `N0 := fn$$0; p := N0`, and every
    * assignment adds an equality between its two variables to the path conditions.
    *
    * The result of a call is such a temporary as well ([[registerCallResult]]): it has the name of the callee's
    * result parameter, and the call assigns it to a temporary or a variable of the caller, e.g. `N0 := f(); r := N0`
    * for `r := f()`.
    *
    * If `term` is such a temporary and equalities in `pcs` equate it with a variable that is not one, directly or
    * through further temporaries, that variable is returned. Among several, one that `state` still holds, as the
    * value of a variable in the store or of a field in the heap, is preferred, because it is printed by its plain
    * name; otherwise the first in the order of `pcs` is taken.
    */
  private def variableEqualToTemporary(term: Term, state: State, pcs: InsertionOrderedSet[Term]): Option[Var] =
    if (isTemporary(term)) {
      val (variables, _) = equalToTemporary(term, pcs)
      variables.find(v => state.g.termExists(v) || state.h.chunkWithSnapExists(v)).orElse(variables.headOption)
    } else {
      None
    }

  /** The result of a call that `term` is, or that equalities in `pcs` equate the temporary `term` with, directly
    * or through further temporaries: e.g. the temporary that the encoding assigns a result to which the source
    * discards (`_ = f()`). */
  private def resultEqualToTemporary(term: Term, pcs: InsertionOrderedSet[Term]): Option[Var] =
    if (isTemporary(term)) {
      val (_, temporaries) = equalToTemporary(term, pcs)
      temporaries.collectFirst { case result: Var if callResults.contains(result) => result }
    } else {
      None
    }

  private def isTemporary(t: Term): Boolean =
    SymbExLogger.isFreshNameVar(t) || SymbExLogger.isBigNVar(t) || callResults.contains(t)

  /** What top-level equalities in `pcs` equate the temporary `term` with, directly or through further temporaries:
    * the variables that are not temporaries, and the temporaries, of which `term` is the first. Both are in the
    * order in which the equalities are found. */
  private def equalToTemporary(term: Term, pcs: InsertionOrderedSet[Term]): (Vector[Var], Vector[Term]) = {
    // Variables not yet `seen` that an equality in `pcs` equates with one of `temporaries`, in the order of `pcs`.
    def equalTo(temporaries: Set[Term], seen: Set[Term]): Vector[Var] =
      pcs.iterator.collect {
        case BuiltinEquals(v: Var, t: Var) if temporaries(t) && !seen(v) => v
        case BuiltinEquals(t: Var, v: Var) if temporaries(t) && !seen(v) => v
      }.toVector.distinct

    @tailrec
    def search(temporaries: Set[Term], seen: Set[Term], found: Vector[Var], visited: Vector[Term])
              : (Vector[Var], Vector[Term]) =
      if (temporaries.isEmpty) (found, visited)
      else {
        val (furtherTemporaries, others) = equalTo(temporaries, seen).partition(isTemporary)
        search(furtherTemporaries.toSet[Term], seen ++ furtherTemporaries ++ others, found ++ others,
          visited ++ furtherTemporaries)
      }

    search(Set(term), Set(term), Vector.empty, Vector(term))
  }

  /** The snapshots that `snapshot` combines, without the conversions between sorts. A function is applied to the
    * snapshot of its precondition: the combination of what the resources of the precondition hold in the heap in
    * which it is applied. A pure condition contributes the unit. */
  private def snapshotParts(snapshot: Term): Seq[Term] = snapshot match {
    case Combine(first, second) => snapshotParts(first) ++ snapshotParts(second)
    case SortWrapper(wrapped, _) => snapshotParts(wrapped)
    case Unit => Seq.empty
    case part => Seq(part)
  }

  /** Whether `part` is one of `snapshots` or a part of one of them (`First`, `Second`), e.g. what a resource in the
    * body of a predicate holds while a chunk holds the snapshot of the predicate instance. */
  @tailrec
  private def isPartOf(part: Term, snapshots: Term => Boolean): Boolean =
    if (snapshots(part)) true
    else part match {
      case First(whole) => isPartOf(whole, snapshots)
      case Second(whole) => isPartOf(whole, snapshots)
      case _ => false
    }

  /** A function whose precondition has resources depends on the heap: its application to the same arguments is a
    * different value in a heap in which those resources hold other values, and it is applied to their snapshot.
    *
    * If `snapshot` is not what the heap of `state` holds, the application is the value of the function in an
    * earlier heap of the path: this is the node after which that heap first held all of `snapshot`, i.e. the last
    * of the nodes after which chunks first held its parts. None if the heap of `state` holds every part, and also
    * if no part is known to have been replaced: a part that no chunk of this logger's maps ever held, e.g. of a
    * quantified resource, says nothing about the heap. */
  private def earlierHeap(snapshot: Term, state: State): Option[ast.Node] = {
    val parts = snapshotParts(snapshot)
    val held = state.h.values.iterator.collect { case chunk: BasicChunk => snapshotParts(chunk.snap) }.flatten.toSet
    val replaced = parts.filterNot(isPartOf(_, held))
    if (replaced.isEmpty) None
    else {
      // what chunks came to hold on the path, in that order: up to the state that is printed, and after it
      val holders = (snaps.iterator ++ laterSnaps.iterator.filterNot { case (snap, _) => snaps.contains(snap) })
        .map { case (snap, (_, node)) => (snapshotParts(snap).toSet, node) }.zipWithIndex.toVector
      def firstHeld(part: Term): Option[(Int, ast.Node)] =
        holders.collectFirst { case ((snapshots, node), time) if isPartOf(part, snapshots) => (time, node) }
      if (replaced.forall(firstHeld(_).isEmpty)) None
      else parts.flatMap(firstHeld).maxByOption(_._1).map(_._2)
    }
  }

  /** Whether two chunks are for the same field location or predicate instance; their permission amounts and
    * snapshots may differ. */
  private def isSameLocation(c1: BasicChunk, c2: BasicChunk): Boolean =
    c1.resourceID == c2.resourceID && c1.id == c2.id && c1.args == c2.args

  /** The chunk that holds the snapshot `snap` in the heap of `state`, if any. If several do, as can happen in a
    * state that joins branches, the one that is recorded for the snapshot is preferred. */
  private def chunkWithSnap(snap: Term, state: State): Option[BasicChunk] = {
    val holders = state.h.values.collect { case chunk: BasicChunk if chunk.snap == snap => chunk }.toSeq
    val recorded = snaps.get(snap).map(_._1)
    holders.find(holder => recorded.exists(isSameLocation(_, holder))).orElse(holders.headOption)
  }

  /** A snapshot, i.e. the value that a field or a predicate instance holds. It is printed as the chunk that holds
    * it in the heap of `state`, which is the chunk of the path that `state` is on. If no chunk of the heap holds
    * it, it gets a name for the value of the chunk that first held it on this path. `neverHeld` is the result if
    * no chunk holds it on this path at all. */
  private def formatHeldValue(term: Term, state: State, pcs: InsertionOrderedSet[Term])(neverHeld: => String): String =
    chunkWithSnap(term, state) match {
      case Some(holder) =>
        // permission for said field of struct exists in heap,
        // refer to it by name
        formatBasicChunk(holder, state, pcs)
      case None => firstHolder(term) match {
        case Some((chunk, node)) =>
          Option(unfoldedFrom.get(chunk)) match {
            case Some(instance) =>
              // only an unfolding expression unfolded a chunk that held the value: it is what the location holds
              // in the instance of the predicate
              formatUnfoldedValue(chunk, instance, node, state, pcs)
            case None =>
              // permission for said field of struct does not exist in heap,
              // it was a previous one, append position
              toVarWithPosition(formatBasicChunk(chunk, state, pcs), node)
          }
        case None => neverHeld
      }
    }

  /** A name for the value that `chunk` held while an `unfolding` expression had unfolded `instance` into it
    * ([[recordUnfolding]]). The value is what the location of `chunk` holds in the instance, so the name is defined
    * as `unfolding instance in location`.
    *
    * The definition is placed where it holds first: at the node after which a chunk of the path first held the
    * instance with this content. That can be an earlier statement than the one that evaluated the expression, which
    * may itself change the instance, as a call does whose precondition looks into a predicate that it then
    * modifies. The permission to the instance is written as [[formatChunks]] writes that chunk, i.e. as the heap of
    * that state shows it. If that is not source code, as for an amount that Silicon has a name of its own for after
    * it took a part of the permission, or if no chunk of a recorded state held the instance, the permission is
    * written as the expression unfolded it, which `instance` is; in the latter case the definition is placed at
    * `node`, at which the expression was evaluated. An instance of another predicate that held the same snapshot
    * first, as one does whose body is the instance alone, is not the instance. */
  private def formatUnfoldedValue(chunk: BasicChunk, instance: BasicChunk, node: ast.Node, state: State,
                                  pcs: InsertionOrderedSet[Term]): String = {
    val holder = firstHolder(instance.snap)
      .filter { case (held, _) => held.resourceID == PredicateID && held.id == instance.id }
    val permission = holder.map { case (held, _) => formatChunks(Seq(held), state, pcs).head }
      .filter(isSourceCode(_, Set.empty))
      .getOrElse(formatChunks(Seq(instance), state, pcs).head)
    val location = formatBasicChunk(chunk, state, pcs)
    nameAtPosition(location, holder.map(_._2).getOrElse(node))(_ + " = unfolding " + permission + " in " + location)
  }

  /** A snapshot that no chunk holds on the path that is formatted cannot be printed. */
  private def notHeld(snap: Term): Nothing = throw new NoSuchElementException("no chunk holds the value " + snap)

  def formatTerm(term: Term, state: State, pcs: InsertionOrderedSet[Term]): String =
    term match {
      case _ if copyOf(term, pcs).isDefined =>
        // A value that was copied in a way that leaves its variable of the source as it is: a parameter into the
        // variable of the body that the source assigns in its place, or a variable to itself. It is the value
        // that the variable got.
        formatTerm(copyOf(term, pcs).get, state, pcs)
      case Var(SuffixedIdentifier(prefix, _, _), _, _) if prefix.name == "$t" =>
        // field of a struct, opaque snappy that came from the precondition
        formatHeldValue(term, state, pcs)(formatSingletonValue(term, state, pcs).getOrElse(notHeld(term)))
      case Var(SuffixedIdentifier(prefix, _, _), _, _) if prefix.name == wildcardAmount =>
        // A wildcard amount: Silicon gives a permission that is written as a wildcard, `acc(x, _)`, a fresh positive
        // amount of its own (`freshARP`), and Gobra writes it as a wildcard too.
        "_"
      case Var(SuffixedIdentifier(prefix, _, _), _, _) if prefix.name.contains("$") && !prefix.name.startsWith("fn$$") =>
        // field of a struct if it has been re-assigned
        formatHeldValue(term, state, pcs) {
          // a value that an assignment stored at a location of a quantified field, e.g. at an element of a slice
          formatSingletonValue(term, state, pcs).getOrElse {
            // this should never happen but keep it just in case
            "\uD83D\uDC09" + term.toString + "\uD83D\uDC09" // HIC SUNT DRACONES
          }
        }
      case _: Var if addressOfTemporary(term, state, pcs).isDefined =>
        // a temporary of the encoding that is defined as an address which no variable has: the address of a field,
        // where the temporary carries the source name of the struct that the field is in, or of a variable that
        // is a function
        formatTerm(addressOfTemporary(term, state, pcs).get, state, pcs)
      case Var(SuffixedIdentifier(prefix, _, _), _, _) =>
        // variable access
        val nameOfEqualVariable =
          variableEqualToTemporary(term, state, pcs).flatMap(v => Try(formatTerm(v, state, pcs)).toOption)
        // A call can bind a variable of the member to its result without an assignment, as the calls do that the
        // encoding generates in the proof that a method implements a method of an interface.
        lazy val nameOfCallTarget = Option.when(callResults.contains(term))(term).flatMap { result =>
          state.g.values.collectFirst {
            case (target, (value, _)) if value == result && !SymbExLogger.isTemporaryName(target.name) =>
              variableExpression(target.name)
          }
        }
        lazy val nameOfUnheldResult = resultEqualToTemporary(term, pcs).flatMap {
          case result @ Var(SuffixedIdentifier(resultParameter, _, _), _, _) =>
            formatUnheldResult(result, resultParameter.name, state, pcs)
          case _ => None
        }
        if (nameOfEqualVariable.isDefined) {
          // the variable referred to is a temporary of Gobra's encoding that the
          // path conditions equate with a variable that is not one (and that can
          // be printed), refer to that variable instead
          nameOfEqualVariable.get
        } else if (nameOfCallTarget.isDefined) {
          nameOfCallTarget.get
        } else if (nameOfUnheldResult.isDefined) {
          // the result of a call that no variable or field holds, or a temporary that is equal to it: the
          // callee's name for it is not a name of the member that is logged
          nameOfUnheldResult.get
        } else if (state.g.termExists(term)) {
          // the variable referred to is the latest version in the store,
          // refer to it by name (`&name` if it has the address of the source variable)
          variableExpression(prefix.name)
        } else {
          if (varAssignedAfterNode.contains(term)) {
            toVarWithPosition(variableExpression(prefix.name), varAssignedAfterNode(term))
          } else {
            "old(" + variableExpression(prefix.name) + ")" // TODO: find better notation
          }
        }
      case v: Var => boundVariableName(v.id.name) // a variable that a quantifier binds (see the Quantification case)
      case Lookup(field, valueMap, at) =>
        // the value of a quantified field at a location
        formatQuantifiedFieldValue(term, field, valueMap, at, state, pcs)
      case SortWrapper(_, _) =>
        // field of a struct, SortWrapper wraps First and Second snapshots
        formatHeldValue(term, state, pcs)(notHeld(term))
      case Unit => "UNIT"
      case Null => "null"
      case True => "true"
      case False => "false"
      case IntLiteral(n) => n.toString
      case App(HeapDepFun(id, _, _), _)
          if isSharedStructDefault(functionApps.get(term).collect { case call: ast.FuncApp => call.funcname }.getOrElse(id.name)) =>
        // Gobra encodes `nil` of a pointer to a struct as the default value of the shared struct.
        "nil"
      case App(HeapDepFun(id, argSorts, resultSort), args) =>
        val member = functionApps.get(term).flatMap(sourceMember)
          .orElse(appliedFunction(term, state).flatMap(sourceMember))
        (variableRoleOf(term, state), member) match {
          case (Some(VariableRole.Value), Some(variable)) => variable.name
          case (Some(VariableRole.Address), Some(variable)) => addressOf(variable.name)
          // a variable that the source of the member has no name for, e.g. one that Go declares as `_`
          case (Some(_), None) => "\uD83E\uDD81" + term.toString + "\uD83E\uDD81" // HIC SUNT LEONES
          case _ =>
            // the first argument is the snapshot of the function's precondition
            val application = formatEncodingFunction(term, args.drop(1), state, pcs).getOrElse(
              formatApplication(member.getOrElse(SourceMember(id.name, hasReceiver = false)), args.drop(1), state, pcs))
            // A variable that a quantifier binds has no value outside of the quantifier, so an application to it
            // cannot be given a name there.
            val hasBoundVariable = args.exists(_.existsDefined { case Var(_: SimpleIdentifier, _, _) => })
            args.headOption.flatMap(earlierQuantifiedHeap(_, state)) match {
              // applied in an earlier heap to quantified permissions
              case Some(Some(node)) if !hasBoundVariable => toVarWithPosition(application, node)
              case Some(_) => "\uD83E\uDD81" + term.toString + "\uD83E\uDD81" // HIC SUNT LEONES
              case None =>
                args.headOption.filterNot(_ => hasBoundVariable).flatMap(earlierHeap(_, state)) match {
                  // The function is applied in an earlier heap, in which it can have another value than in the
                  // heap of `state`: like an earlier value of a variable or a field, it gets a name of its own.
                  case Some(node) => toVarWithPosition(application, node)
                  case None => application
                }
            }
        }
      case App(DomainFun(pair, _, _), Seq(Null, App(DomainFun(nilType, _, _), Seq())))
          if pair.name.startsWith("tuple2[") && nilType.name.startsWith("nil_Types[") =>
        // Gobra encodes `nil` of an interface type as the pair of no value and the type of nil
        // (InterfaceEncoding: R[ nil: interface{...} ] -> tuple2(null, nilT)).
        "nil"
      case InterfaceValue(_, value, _) =>
        // a value of the source in a value of an interface type: the source converts it where one is expected
        formatTerm(value, state, pcs)
      case Unboxed(InterfaceValue(_, value, _)) =>
        // what such an interface value holds, e.g. the receiver in the body of an unfolded predicate
        formatTerm(value, state, pcs)
      case App(DomainFun(part, _, _), Seq(InterfaceValue(boxed, _, _))) if part.name.startsWith("get0of2[") =>
        formatTerm(boxed, state, pcs)
      case DynamicTypeOf(InterfaceValue(_, _, dynamicType)) => formatTerm(dynamicType, state, pcs)
      case DynamicTypeOf(value) => "typeOf(" + formatTerm(value, state, pcs) + ")"
      case TupleField(index, value) if tupleFields(value, pcs).exists(_.isDefinedAt(index)) =>
        // a field of a struct value that is built from the values of its fields is the value of that field
        formatTerm(tupleFields(value, pcs).get(index), state, pcs)
      case App(DomainFun(id, argSorts, resultSort), args) =>
        // the getter of a field of a shared struct is the address of the field: its value is what the heap holds
        formatStructField(term, state, pcs).map(addressOf)
          .orElse(formatAdtFunction(term, state, pcs))
          .orElse(formatCollectionFunction(term, state, pcs))
          // a type as a value of the source is a type expression
          .orElse(formatType(term, state).map("type[" + _ + "]"))
          .getOrElse {
          id.name + "(" + args.map(formatTerm(_, state, pcs)).mkString(", ") + ")"
        }
      case Quantification(q, vars, body, trigger, name, isGlobal, weight) =>
        // Bound variables are not in the store, so the Var case below would print them like earlier versions
        // (`old(i)`, or `in(i)` in a loop). They are printed as placeholders first, and then get their name of the
        // source ([[boundVariableName]]), with a number appended if the body has that name for something else:
        // e.g. a callee's postcondition `forall i :: ... rest[i]` with the caller's `xs[i:]` for `rest` is
        // `forall i0 Int :: (... ((xs)[i:])[i0])`, where `i` is the caller's.
        val placeholders = boundPlaceholders(vars)
        val (declarations, named) =
          namedBoundVariables(formatTerm(body.replace(vars, placeholders), state, pcs), vars, placeholders, {
            case Var(SuffixedIdentifier(prefix, _, _), _, _) => boundVariableName(prefix.name)
            case variable => boundVariableName(variable.id.name)
          })
        val qString = if (q == Forall) { "forall" } else { "exists" }
        qString + " " + declarations.mkString(", ") + " :: (" + named + ")"
      case Plus(p0, p1) => "(" + formatTerm(p0, state, pcs) + " + " + formatTerm(p1, state, pcs) + ")"
      case Minus(p0, p1) => "(" + formatTerm(p0, state, pcs) + " - " + formatTerm(p1, state, pcs) + ")"
      case Times(p0, p1) => "(" + formatTerm(p0, state, pcs) + " * " + formatTerm(p1, state, pcs) + ")"
      case Div(p0, p1) => "(" + formatTerm(p0, state, pcs) + " / " + formatTerm(p1, state, pcs) + ")"
      case Mod(p0, p1) => "(" + formatTerm(p0, state, pcs) + " % " + formatTerm(p1, state, pcs) + ")"
      case Ite(p0, p1, p2) =>
        "(" + formatTerm(p0, state, pcs) + " ? " + formatTerm(p1, state, pcs) + " : " + formatTerm(p2, state, pcs) + ")"
      case equality: BuiltinEquals if adtDiscriminator(equality, state).isDefined =>
        val (value, clause) = adtDiscriminator(equality, state).get
        formatTerm(value, state, pcs) + ".is" + clause
      case Not(equality: BuiltinEquals) if adtDiscriminator(equality, state).isDefined =>
        "(!" + formatTerm(equality, state, pcs) + ")" // before the != sugar below
      case BuiltinEquals(Lookup(field0, _, at0), Lookup(field1, _, at1)) if field0 == field1 && at0 == at1 =>
        // Silicon relates the field value functions of its chunks at a location, e.g. a summary to a chunk: both
        // are the location's value, and the equation says nothing that the source can write
        "\uD83E\uDD81" + term.toString + "\uD83E\uDD81" // HIC SUNT LEONES
      case BuiltinEquals(p0, p1) =>
        val (left, right) = formatCompared(p0, p1, state, pcs)
        "(" + left + " == " + right + ")"
      case CustomEquals(p0, p1) => "(" + formatTerm(p0, state, pcs) + " === " + formatTerm(p1, state, pcs) + ")"
      case Less(p0, p1) => "(" + formatTerm(p0, state, pcs) + " < " + formatTerm(p1, state, pcs) + ")"
      case AtMost(p0, p1) => "(" + formatTerm(p0, state, pcs) + " <= " + formatTerm(p1, state, pcs) + ")"
      case Greater(p0, p1) => "(" + formatTerm(p0, state, pcs) + " > " + formatTerm(p1, state, pcs) + ")"
      case AtLeast(p0, p1) => "(" + formatTerm(p0, state, pcs) + " >= " + formatTerm(p1, state, pcs) + ")"
      case Not(BuiltinEquals(p0, p1)) =>
        val (left, right) = formatCompared(p0, p1, state, pcs)
        "(" + left + " != " + right + ")" // syntactic sugar for !=
      case Not(p) => "(" + "!" + formatTerm(p, state, pcs) + ")"
      case Or(ts) => "(" + ts.map(formatTerm(_, state, pcs)).mkString(" || ") + ")"
      case And(ts) => "(" + ts.map(formatTerm(_, state, pcs)).mkString(" && ") + ")"
      case Implies(p0, p1) => "(" + formatTerm(p0, state, pcs) + " ==> " + formatTerm(p1, state, pcs) + ")"
      case NoPerm => "0.0"
      case FullPerm => "1.0"
      case FractionPermLiteral(r) => r.numerator.toString + "/" + r.denominator.toString
      case FractionPerm(n, d) => "(" + formatTerm(n, state, pcs) + "/" + formatTerm(d, state, pcs) + ")"
      case PermPlus(p0, p1) => "(" + formatTerm(p0, state, pcs) + "+" + formatTerm(p1, state, pcs) + ")"
      case PermMinus(p0, p1) => "(" + formatTerm(p0, state, pcs) + "-" + formatTerm(p1, state, pcs) + ")"
      case PermTimes(p0, p1) => "(" + formatTerm(p0, state, pcs) + "*" + formatTerm(p1, state, pcs) + ")"
      case PermIntDiv(p, divisor) => "(" + formatTerm(p, state, pcs) + "/" + formatTerm(divisor, state, pcs) + ")"
      case PermLess(p0, p1) => "(" + formatTerm(p0, state, pcs) + "<" + formatTerm(p1, state, pcs) + ")"
      case PermAtMost(p0, p1) => "(" + formatTerm(p0, state, pcs) + "<=" + formatTerm(p1, state, pcs) + ")"
      case SeqRanged(p0, p1) => "[" + formatTerm(p0, state, pcs) + ".." + formatTerm(p1, state, pcs) + "]"
      case SeqNil(_) => emptyCollectionType(term.sort) + "{}"
      case SeqSingleton(p) => sequenceLiteralType(term.sort) + "{" + formatTerm(p, state, pcs) + "}"
      case SeqAppend(p0, p1) => "(" + formatTerm(p0, state, pcs) + " ++ " + formatTerm(p1, state, pcs) + ")"
      case SeqDrop(p0, p1) => "(" + formatTerm(p0, state, pcs) + ")[" + formatTerm(p1, state, pcs) + ":]"
      case SeqTake(p0, p1) => "(" + formatTerm(p0, state, pcs) + ")[:" + formatTerm(p1, state, pcs) + "]"
      case SeqLength(elements) if arrayOfElements(elements, state).isDefined =>
        // the length of an array value, whose elements the encoding has as a sequence
        "len(" + formatTerm(arrayOfElements(elements, state).get, state, pcs) + ")"
      case SeqAt(elements, index) if arrayOfElements(elements, state).isDefined =>
        // an element of an array value
        formatOperand(arrayOfElements(elements, state).get, state, pcs) + "[" + formatTerm(index, state, pcs) + "]"
      case SeqLength(p) => "len(" + formatTerm(p, state, pcs) + ")"
      case SeqAt(p0, p1) => "(" + formatTerm(p0, state, pcs) + ")[" + formatTerm(p1, state, pcs) + "]"
      case SeqUpdate(p0, p1, p2) =>
        // Gobra's update of a sequence, `s[i = v]`
        "(" + formatTerm(p0, state, pcs) + ")[" + formatTerm(p1, state, pcs) + " = " + formatTerm(p2, state, pcs) + "]"
      case SeqIn(p0, p1) => "(" + formatTerm(p1, state, pcs) + " elem " + formatTerm(p0, state, pcs) + ")"
      case EmptySet(_) => emptyCollectionType(term.sort) + "{}"
      case SetAdd(p0, p1) => "(" + formatTerm(p0, state, pcs) + " union {" + formatTerm(p1, state, pcs) + "})"
      case SetDifference(p0, p1) => "(" + formatTerm(p0, state, pcs) + " setminus " + formatTerm(p1, state, pcs) + ")"
      case SetIn(p0, p1) => "(" + formatTerm(p0, state, pcs) + " elem " + formatTerm(p1, state, pcs) + ")"
      case SetIntersection(p0, p1) => "(" + formatTerm(p0, state, pcs) + " intersection " + formatTerm(p1, state, pcs) + ")"
      case SetUnion(p0, p1) => "(" + formatTerm(p0, state, pcs) + " union " + formatTerm(p1, state, pcs) + ")"
      case SingletonSet(p) => "set[]{" + formatTerm(p, state, pcs) + "}"
      case App(taken: Macro, _) =>
        // An amount that Silicon took from a chunk and that is not written out ([[writtenOut]]): its name, without
        // its arguments, e.g. the encoded location of a quantified chunk that it was taken at.
        "\uD83E\uDD81" + taken.id.name + "\uD83E\uDD81" // HIC SUNT LEONES
      case _ => "\uD83E\uDD81" + term.toString + "\uD83E\uDD81" // HIC SUNT LEONES
    }

  private val ShStructPattern = """ShStructget(\d+)of(\d+)(.*)""".r

  /** What a domain function denotes in a front end's encoding of ADTs, slices or arrays
    * ([[SymbExLogger.domainFunctionRole]]), in the source of this logger's member. Silicon names the symbol of a
    * domain function after its declaration and its result sort, e.g. `X_tag[Int]`. */
  private def domainFunctionRoleOf(function: DomainFun, state: State): Option[DomainFunctionRole] =
    for {
      roleOf <- SymbExLogger.domainFunctionRole
      name = function.id.name.stripSuffix(s"[${function.resultSort}]")
      declaration <- state.program.findDomainFunctionOptionally(name)
      role <- roleOf(declaration, member)
    } yield role

  /** The value and the clause of an ADT discriminator `value.isClause`, which is encoded as the comparison of the
    * value's tag with the clause's tag (in either order). */
  private def adtDiscriminator(equality: BuiltinEquals, state: State): Option[(Term, String)] = {
    def discriminator(tag: Term, clauseTag: Term): Option[(Term, String)] = (tag, clauseTag) match {
      case (App(tagFunction: DomainFun, Seq(value)), App(clauseTagFunction: DomainFun, Seq())) =>
        (domainFunctionRoleOf(tagFunction, state), domainFunctionRoleOf(clauseTagFunction, state)) match {
          case (Some(DomainFunctionRole.Tag), Some(DomainFunctionRole.ClauseTag(clause))) => Some((value, clause))
          case _ => None
        }
      case _ => None
    }
    discriminator(equality.p0, equality.p1).orElse(discriminator(equality.p1, equality.p0))
  }

  /** Applications of the domain functions of an ADT encoding in Gobra's syntax: constructor literals, field
    * accesses and `len`. Discriminators are printed by `formatTerm`, which sees the whole comparison of tags. The
    * default value and a tag outside such a comparison have no source syntax: they are marked unknown, so that the
    * JSON log leaves out the terms that mention them. */
  private def formatAdtFunction(term: Term, state: State, pcs: InsertionOrderedSet[Term]): Option[String] = term match {
    case App(function: DomainFun, args) =>
      domainFunctionRoleOf(function, state).flatMap { role =>
        (role, args) match {
          case (DomainFunctionRole.Constructor(clause, fields), _) =>
            val values = args.map(formatTerm(_, state, pcs))
            val elements =
              if (fields.size == values.size) fields.zip(values).map { case (field, value) => field + ": " + value }
              else values
            Some(clause + "{" + elements.mkString(", ") + "}")
          case (DomainFunctionRole.Destructor(field), Seq(value)) => Some(formatTerm(value, state, pcs) + "." + field)
          case (DomainFunctionRole.Rank, Seq(value)) => Some("len(" + formatTerm(value, state, pcs) + ")")
          case (DomainFunctionRole.Tag | DomainFunctionRole.ClauseTag(_) | DomainFunctionRole.Default, _) =>
            Some("🦁" + term.toString + "🦁") // HIC SUNT LEONES
          case _ => None
        }
      }
    case _ => None
  }

  /** The function of the Viper program that `application` applies. An opaque call may use a limited backend
    * symbol: the application of the program that was recorded for the term still names the function, without
    * parsing that symbol. */
  private def appliedFunction(application: Term, state: State): Option[ast.Function] = application match {
    case App(function: HeapDepFun, _) =>
      state.program.findFunctionOptionally(
        functionApps.get(application).collect { case call: ast.FuncApp => call.funcname }.getOrElse(function.id.name))
    case _ => None
  }

  /** What `application` has of a variable of the source, if a front end encodes the variable as the function that
    * it applies ([[SymbExLogger.variableRole]]), e.g. Gobra a global variable: the application is the variable or
    * its address then, and not a call. */
  private def variableRoleOf(application: Term, state: State): Option[VariableRole] =
    SymbExLogger.variableRole.flatMap { roleOf =>
      functionApps.get(application).flatMap(roleOf).orElse(appliedFunction(application, state).flatMap(roleOf))
    }

  /** What the function of the Viper program that `application` applies denotes in a front end's encoding, e.g. of
    * slices and arrays ([[SymbExLogger.functionRole]]). A function can be applied by its limited version, which
    * denotes the same. */
  private def functionRoleOf(application: Term, state: State): Option[FunctionRole] = application match {
    case App(function: HeapDepFun, _) =>
      for {
        roleOf <- SymbExLogger.functionRole
        name = functionApps.get(application).collect { case call: ast.FuncApp => call.funcname }
          .getOrElse(function.id.name.stripSuffix("%limited"))
        declaration <- state.program.findFunctionOptionally(name)
        role <- roleOf(declaration)
      } yield role
    case _ => None
  }

  /** The arguments of `term` if it applies a function of the Viper program that denotes `role`
    * ([[functionRoleOf]]), without the first one, which is the snapshot of the function's precondition. */
  private def argumentsOf(term: Term, role: FunctionRole, state: State): Option[Seq[Term]] = term match {
    case App(_: HeapDepFun, arguments) if functionRoleOf(term, state).contains(role) => Some(arguments.drop(1))
    case _ => None
  }

  /** The arguments of `term` if it applies a domain function that denotes `role` ([[domainFunctionRoleOf]]). */
  private def argumentsOf(term: Term, role: DomainFunctionRole, state: State): Option[Seq[Term]] = term match {
    case App(function: DomainFun, arguments) if domainFunctionRoleOf(function, state).contains(role) => Some(arguments)
    case _ => None
  }

  /** The pointer to an array whose elements are in the heap, if `term` is the array that it points to
    * ([[FunctionRole.PointedArray]]). */
  private def pointerToArray(term: Term, state: State): Option[Term] =
    argumentsOf(term, FunctionRole.PointedArray, state).collect { case Seq(pointer) => pointer }

  /** The array value, if `term` is its elements as a sequence ([[FunctionRole.ArrayElements]]). */
  private def arrayOfElements(term: Term, state: State): Option[Term] =
    argumentsOf(term, FunctionRole.ArrayElements, state).collect { case Seq(array) => array }

  /** A slice, an array value or an array that a pointer points to, as the operand of an index or slice expression
    * (`operand[...]`) or of `len` and `cap`. An array that a pointer points to is written with the pointer, as Go
    * allows: `p` for `p[i]`, and `a` for `&a`. An operand that starts with a unary operator is put in parentheses
    * ([[selectedFrom]]). */
  private def formatOperand(term: Term, state: State, pcs: InsertionOrderedSet[Term]): String =
    selectedFrom(formatTerm(pointerToArray(term, state).getOrElse(term), state, pcs))

  /** The location of an element ([[DomainFunctionRole.ArrayElement]]) as an expression of the source: `s[i]` for the
    * element `i` of the slice `s`, i.e. the element at `s`'s offset plus `i` in `s`'s array, and `p[i]` for the
    * element `i` of the array that the pointer `p` points to (`a[i]` for `&a`). In a path condition, the expression
    * stands for the value at the location, and `&s[i]` is the location itself. None for other locations of the
    * encoding, e.g. an element of a slice's array that is not written with the slice. */
  private def formatElementLocation(term: Term, state: State, pcs: InsertionOrderedSet[Term]): Option[String] =
    elementOf(term, state).map { case (indexed, position) =>
      formatOperand(indexed, state, pcs) + "[" + formatTerm(position, state, pcs) + "]"
    }

  /** The slice or the array that a pointer points to, and the index, if `term` is the location of an element of it
    * ([[DomainFunctionRole.ArrayElement]]): the slice `s` and `i` for the element `i` of `s`, i.e. the element at `s`'s
    * offset plus `i` in `s`'s array, and the array and `i` for the element `i` of an array that a pointer points to. */
  private def elementOf(term: Term, state: State): Option[(Term, Term)] =
    argumentsOf(term, DomainFunctionRole.ArrayElement, state) match {
      case Some(Seq(array, index)) =>
        (argumentsOf(array, DomainFunctionRole.SliceArray, state), argumentsOf(index, FunctionRole.Sum, state)) match {
          case (Some(Seq(slice)), Some(Seq(offset, position)))
              if argumentsOf(offset, DomainFunctionRole.SliceOffset, state).contains(Seq(slice)) =>
            Some((slice, position))
          case _ =>
            pointerToArray(array, state).map(_ => (array, index))
        }
      case _ => None
    }

  /** The element of a slice or of an array that a chunk of `field` is for, at `location`
    * ([[formatElementLocation]]), if `field` holds the value at a location ([[SymbExLogger.isPointerTarget]]). A
    * location whose slice or pointer cannot be printed is left to the encoding (see `notHeld`). */
  private def formatElement(location: Term, field: String, state: State, pcs: InsertionOrderedSet[Term]): Option[String] =
    if (holdsPointerTarget(field, state)) Try(formatElementLocation(location, state, pcs)).toOption.flatten else None

  /** Applications of the domain functions of an encoding of slices and arrays in Gobra's syntax: lengths,
    * capacities and the locations of elements, `&s[i]`. The other domain functions of such an encoding, e.g. the
    * array and the offset of a slice, have no source syntax: they keep their encoded names. */
  private def formatCollectionFunction(term: Term, state: State, pcs: InsertionOrderedSet[Term]): Option[String] =
    term match {
      case App(function: DomainFun, arguments) =>
        (domainFunctionRoleOf(function, state), arguments) match {
          case (Some(DomainFunctionRole.Length), Seq(value)) => Some("len(" + formatLengthOperand(value, state, pcs) + ")")
          case (Some(DomainFunctionRole.Capacity), Seq(value)) => Some("cap(" + formatLengthOperand(value, state, pcs) + ")")
          case (Some(DomainFunctionRole.ArrayElement), _) => formatElementLocation(term, state, pcs).map(addressOf)
          case _ => None
        }
      case _ => None
    }

  /** The operand of `len` or `cap`: an array that a pointer points to is written with the pointer, as Go allows,
    * e.g. `len(p)`, and `len(a)` for `&a`. */
  private def formatLengthOperand(term: Term, state: State, pcs: InsertionOrderedSet[Term]): String =
    pointerToArray(term, state) match {
      case Some(pointer) => selectedFrom(formatTerm(pointer, state, pcs))
      case None => formatTerm(term, state, pcs)
    }

  /** An application of a function of a front end's encoding of slices, arrays and interfaces ([[functionRoleOf]]) in
    * Gobra's syntax: a sum, a slice expression `s[low:high]` or `s[low:high:max]`, the conversion `seq(...)` of a
    * slice or an array, `nil`, the value that an assertion returns, e.g. a type assertion `v.(T)`, and the dynamic
    * type `typeOf(v)`. `arguments` are the arguments of the Viper function without the snapshot of its
    * precondition. An array that a pointer points to has no syntax of its own: it is marked unknown, so that the
    * path conditions that mention it are left out. None if the function has no role or the arguments do not fit
    * it. */
  private def formatEncodingFunction(term: Term, arguments: Seq[Term], state: State, pcs: InsertionOrderedSet[Term])
                                    : Option[String] =
    (functionRoleOf(term, state), arguments) match {
      case (Some(FunctionRole.Sum), Seq(left, right)) =>
        Some("(" + formatTerm(left, state, pcs) + " + " + formatTerm(right, state, pcs) + ")")
      case (Some(FunctionRole.ArrayElements | FunctionRole.SliceElements), Seq(value)) =>
        Some("seq(" + formatTerm(value, state, pcs) + ")")
      case (Some(FunctionRole.Slicing), Seq(operand, low, high, bounds @ _*)) if bounds.size <= 1 =>
        Some(formatOperand(operand, state, pcs) + "[" + (Seq(low, high) ++ bounds).map(formatTerm(_, state, pcs)).mkString(":") + "]")
      case (Some(FunctionRole.NilValue), Seq()) => Some("nil")
      case (Some(FunctionRole.PointedArray), _) => Some("🦁" + term.toString + "🦁") // HIC SUNT LEONES
      case (Some(FunctionRole.Asserted), Seq(condition, value)) =>
        Some(formatTypeAssertion(condition, value, state, pcs).getOrElse(formatTerm(value, state, pcs)))
      case (Some(FunctionRole.DynamicType), Seq(value)) => Some("typeOf(" + formatTerm(value, state, pcs) + ")")
      case _ => None
    }

  /** The type assertion `v.(T)` that Gobra checks with `condition` before it takes `value` ([[FunctionRole.Asserted]];
    * InterfaceEncoding: R[ e.(T) ] -> assert behavioralSubtype(TYPE_OF([e]), T); VALUE_OF([e], [T])): `condition`
    * states that the dynamic type of `v` implements T ([[DomainFunctionRole.Subtype]]), and `value` is `v` itself if
    * T is an interface type, else what `v` holds ([[Unboxed]]). None for other assertions, for a `v` that converts a
    * value of the source, which the source has as the value ([[InterfaceValue]]) and whose assertion is the value,
    * and for a type T that has no syntax ([[formatType]]). */
  private def formatTypeAssertion(condition: Term, value: Term, state: State, pcs: InsertionOrderedSet[Term])
                                 : Option[String] =
    for {
      Seq(dynamicType, asserted) <- argumentsOf(condition, DomainFunctionRole.Subtype, state)
      interfaceValue <- dynamicTypeOf(dynamicType, state)
      if InterfaceValue.unapply(interfaceValue).isEmpty
      if value == interfaceValue || Unboxed.unapply(value).contains(interfaceValue)
      typ <- formatType(asserted, state)
    } yield selectedFrom(formatTerm(interfaceValue, state, pcs)) + ".(" + typ + ")"

  /** The value `v` of an interface type whose dynamic type `term` is: `get1of2(v)` ([[DynamicTypeOf]]), or the
    * application of a function that also states the interface type that `v` has ([[FunctionRole.DynamicType]]). */
  private def dynamicTypeOf(term: Term, state: State): Option[Term] = term match {
    case DynamicTypeOf(value) => Some(value)
    case _ => argumentsOf(term, FunctionRole.DynamicType, state).collect { case Seq(value) => value }
  }

  /** The type of the source that `term` encodes ([[DomainFunctionRole.Type]]) as the source writes it, e.g. `*Cell`:
    * its syntax with the types that it is built from. None if it, or a type that it is built from, has no syntax. */
  private def formatType(term: Term, state: State): Option[String] = term match {
    case App(function: DomainFun, arguments) =>
      domainFunctionRoleOf(function, state).collect {
        case DomainFunctionRole.Type(syntax) if syntax.size == arguments.size + 1 => syntax
      }.flatMap { syntax =>
        val types = arguments.flatMap(formatType(_, state))
        Option.when(types.size == arguments.size)(
          syntax.head + types.zip(syntax.tail).map { case (typ, part) => typ + part }.mkString)
      }
    case _ => None
  }

  /** Gobra's `shStructDefault_<fields>()` (StructEncoding's default of a shared struct `T@`), which is how Gobra
    * encodes `nil` of type `*T` for a struct type T (PointerEncoding: [nil: *T°] -> [dflt(T@)]). It takes no
    * arguments; the `%limited` symbol of opaque calls is matched too. */
  private def isSharedStructDefault(functionName: String): Boolean =
    functionName.takeWhile(_ != '%').startsWith("shStructDefault_")

  private def formatStructField(term: Term, state: State, pcs: InsertionOrderedSet[Term]): Option[String] = term match {
    case App(DomainFun(id, _, _), Seq(base)) =>
      id.name match {
        case ShStructPattern(index, _, _) =>
          val fieldName = for {
            node <- functionApps.get(term)
            finder <- SymbExLogger.sourceNameFinder
            name <- finder(node)
          } yield name
          // `base` is a pointer to the struct
          Some(selectedFrom(formatTerm(base, state, pcs)) + "." + fieldName.getOrElse("#" + index))
        case _ => None
      }
    case _ => None
  }

  /** The location `pointer.field` as an expression of the source, the target of `pointer`: `x` if `pointer` is the
    * address of a variable `x`, and `*p` if it is printed as any other pointer `p`. This needs a front end that
    * reports `field` as the target of pointers ([[SymbExLogger.isPointerTarget]]), and a pointer that the source
    * can have: a variable, a value that the heap holds or held (e.g. the target of a pointer to a pointer, or a
    * field of a struct), or the result of a function. A reference that only the encoding has, e.g. the location of
    * an element of an array, has no target that is printed. */
  private def formatPointerTarget(pointer: Term, field: String, state: State, pcs: InsertionOrderedSet[Term])
                                 : Option[String] = {
    val isTarget = holdsPointerTarget(field, state)
    val isSourcePointer = pointer match {
      case _: Var | _: SortWrapper | App(_: HeapDepFun, _) => true
      case _ => false
    }
    // a value that no chunk ever held on this path cannot be printed (see `notHeld`), and so neither can its target
    if (isTarget && isSourcePointer) Try(formatTerm(pointer, state, pcs)).toOption.map(targetOf) else None
  }

  /** Whether the field of the Viper program called `field` holds the value at a location, i.e. the target of a
    * pointer ([[SymbExLogger.isPointerTarget]]). */
  private def holdsPointerTarget(field: String, state: State): Boolean =
    SymbExLogger.isPointerTarget.exists { holdsTarget =>
      state.program.findFieldOptionally(field).exists(holdsTarget)
    }

  /** The location that a chunk of a field is for, as an expression of the source: a field of a struct, an element
    * of a slice or an array ([[formatElement]]), or the target of a pointer ([[formatPointerTarget]]). None if the
    * chunk can only be printed by its encoding. */
  private def formatFieldLocation(chunk: BasicChunk, state: State, pcs: InsertionOrderedSet[Term]): Option[String] =
    formatLocation(chunk.args.head, chunk.id.name, state, pcs)

  /** The location of `field` for `receiver` as an expression of the source ([[formatFieldLocation]]). */
  private def formatLocation(receiver: Term, field: String, state: State, pcs: InsertionOrderedSet[Term]): Option[String] =
    formatStructField(receiver, state, pcs)
      .orElse(formatElement(receiver, field, state, pcs))
      .orElse(formatPointerTarget(receiver, field, state, pcs))

  /** What a chunk is for: the location of a chunk of a field, which in a path condition stands for the value that
    * the location holds, or the instance of a predicate. */
  def formatBasicChunk(basicChunk: BasicChunk, state: State, pcs: InsertionOrderedSet[Term]): String = {
    val s = basicChunk.snap match {
      case Unit => " == UNIT"
      case Null => " == null"
      case IntLiteral(n) => " == " + n.toString
      case True => " == true"
      case False => " == false"
      case Var(SuffixedIdentifier(prefix, _, _), _, _) if prefix.name == "$t" => ""
      case Var(SuffixedIdentifier(prefix, _, _), _, _) if prefix.name.contains("$") => ""
      case Var(SuffixedIdentifier(prefix, separator, suffix), _, _) => "\u8B8A\u6578" + variableName(prefix.name) + separator + suffix
      case _ => ""
    }
    basicChunk.resourceID match {
      case FieldID =>
        formatFieldLocation(basicChunk, state, pcs).getOrElse(formatEncodedField(basicChunk))
      case PredicateID =>
        formatApplication(predicateMember(basicChunk, state), basicChunk.args, state, pcs) + s
      case _ => ""
    }
  }

  /** A chunk of a field for which the source has no expression, by its encoding. */
  private def formatEncodedField(chunk: BasicChunk): String = "{" + chunk.args.head.toString + "}#" + chunk.id.name

  /** Whether `chunk`, which the state after `node` holds, holds what a source variable has when it is declared:
    * the variable is one whose address a variable of the program has ([[VariableRole.Address]]), `chunk` is for
    * the variable or, if that is a struct, for one of its fields ([[structAddress]]), and no chunk for the location
    * has held a value on this path yet.
    * The first assignment replaces that value, and like what other variables have when they are declared
    * ([[ignoreTerm]]), it is ignored: the statements that the encoding declares and assigns the variable with have
    * the same position, so the two values would get the same name once neither is held any more. As for other
    * variables, this does not go for a variable that the source assigns in place of a result.
    *
    * A variable whose address is a function of the program ([[variableRoleOf]]), e.g. a global variable of Gobra,
    * can be used by every member, but only one declares it: the one with the statement that allocates the variable,
    * which a front end generates from the declaration, at the position of the function. That is `node` then. In
    * other members, the first chunk for the variable comes from a specification, and holds an ordinary value.
    *
    * The encoding reaches the fields of a struct through copies of its address, so the locations are compared
    * without these temporaries ([[withoutTemporaries]]), by the path conditions `pcs` of the state. */
  private def holdsDeclaredValue(chunk: BasicChunk, node: ast.Node, state: State,
                                 pcs: InsertionOrderedSet[Term]): Boolean =
    chunk.resourceID == FieldID && {
      val location = chunk.args.map(withoutTemporaries(_, pcs))
      val isDeclared = structAddress(location.head) match {
        // a temporary of the encoding is not a variable of the source: e.g. the struct that `new` allocates, whose
        // fields are not assigned again. Its name can be the one of a temporary in the body of a predicate that
        // has the address of a struct, which is registered when the predicate is unfolded.
        case Var(SuffixedIdentifier(prefix, _, _), _, _) =>
          addressVariables.contains(prefix.name) && !resultVariables.contains(prefix.name) &&
            !SymbExLogger.isTemporaryName(prefix.name)
        case variable if variableRoleOf(variable, state).contains(VariableRole.Address) =>
          (appliedFunction(variable, state).map(_.pos), node) match {
            case (Some(declared: ast.AbstractSourcePosition), statement: ast.Positioned) => statement.pos == declared
            case _ => false
          }
        case _ => false
      }
      isDeclared && !snaps.valuesIterator.exists { case (holder, _) =>
        holder.resourceID == FieldID && holder.id == chunk.id &&
          holder.args.map(withoutTemporaries(_, pcs)) == location
      }
    }

  /** The address of the struct that `location` is in: a field of the struct, or of a struct that is a field of it.
    * Another address is its own, e.g. the address of a variable. */
  @tailrec
  private def structAddress(location: Term): Term = location match {
    case App(_, Seq(struct)) if isFieldAddress(location) => structAddress(struct)
    case _ => location
  }

  /** Whether `term` is the address of a field of a struct ([[formatStructField]]). */
  private def isFieldAddress(term: Term): Boolean = term match {
    case App(DomainFun(id, _, _), Seq(_)) => ShStructPattern.matches(id.name)
    case _ => false
  }

  /** `term` without the temporaries of the encoding that the path conditions define: an assignment to a temporary
    * adds an equality that defines it, and the temporary is replaced by what it is defined as. E.g. Gobra copies
    * the address of a struct before it accesses the fields (`fn$$0 := c_V1`), and so the address of a field that is
    * a struct (`fn$$1 := ShStructget0of2(fn$$0)`) and a struct value that it assigns (`fn$$2 := tuple2(v, 0)`). */
  private def withoutTemporaries(term: Term, pcs: InsertionOrderedSet[Term], replaced: Set[Term] = Set.empty): Term =
    term.transform {
      // a temporary that is being `replaced` already is defined through itself, e.g. two that are equal to each other
      case temporary: Var if !replaced(temporary) =>
        definitionOfTemporary(temporary, pcs).fold[Term](temporary)(withoutTemporaries(_, pcs, replaced + temporary))
    }()

  /** What the path conditions define `term` as, if it is a temporary of the encoding: the assignment to it adds an
    * equality that defines it. */
  private def definitionOfTemporary(term: Term, pcs: InsertionOrderedSet[Term]): Option[Term] =
    Option.when(SymbExLogger.isFreshNameVar(term) || SymbExLogger.isBigNVar(term))(term).flatMap { temporary =>
      pcs.iterator.collectFirst { case BuiltinEquals(`temporary`, definition) => definition }
    }

  /** Whether the chunk that holds `snap` is recorded so that `snap` can be printed as a value: `snap` is a value
    * that Silicon made up, or a part of a snapshot in the sort of a value. */
  private def isValueSnapshot(snap: Term): Boolean = snap match {
    case Var(SuffixedIdentifier(prefix, _, _), _, _) => prefix.name.contains("$")
    case _: SortWrapper => true
    case _ => false
  }

  /** An `unfolding` expression was evaluated. In the state `before`, it took the amount `permission` of the instance
    * `predicate(arguments)`, which holds `snapshot`, and unfolded it into the chunks of `unfolded`, the state in
    * which it evaluated its body. Afterwards these chunks are gone, but the path conditions keep what the body of the
    * predicate says about the values that they hold.
    *
    * The chunks that hold a value that no chunk of `before` holds are therefore recorded, like the chunks of the
    * states after statements ([[populateSnaps]]), so that the value can be printed: as what the location holds in
    * the instance ([[formatUnfoldedValue]]). A chunk that was recorded for the value before stays recorded. */
  def recordUnfolding(before: State, predicate: String, arguments: Seq[Term], permission: Term, snapshot: Term,
                      unfolded: State): Unit = whenEnabled {
    // the instance as the expression unfolded it: the chunks of the heap that provided it can have other amounts
    val instance = BasicChunk(PredicateID, BasicChunkIdentifier(predicate), arguments, None,
      snapshot.convert(sorts.Snap), None, permission, None)
    val heldBefore = before.h.values.collect { case chunk: BasicChunk => chunk.snap }.toSet
    unfolded.h.values.foreach {
      case chunk: BasicChunk if isValueSnapshot(chunk.snap) && !heldBefore(chunk.snap) && !snaps.contains(chunk.snap) =>
        snaps += chunk.snap -> (chunk, lastNode)
        unfoldedFrom.put(chunk, instance)
      case _ =>
    }
  }

  /** Records `chunk` as the holder of its value after `node`, unless a chunk held that value on this path before:
    * whether it is recorded now. What a variable has when it is declared is ignored ([[holdsDeclaredValue]]). */
  private def recordHolder(chunk: BasicChunk, node: ast.Node, state: State, pcs: InsertionOrderedSet[Term]): Boolean =
    !snaps.contains(chunk.snap) && {
      if (holdsDeclaredValue(chunk, node, state, pcs)) termsToIgnore += chunk.snap
      snaps += chunk.snap -> (chunk, node)
      true
    }

  /** A chunk of a quantified field that is for a single location, as a chunk of that location: it holds the value
    * that its field value function has there. Silicon has such a chunk for every location of a field that is
    * quantified somewhere in the program, e.g. for a variable of the type of the elements of an array. */
  private def singleLocation(chunk: QuantifiedFieldChunk): Option[BasicChunk] = chunk.singletonRcvr.map { receiver =>
    BasicChunk(FieldID, chunk.id, Seq(receiver), None, chunk.valueAt(receiver), None,
      chunk.perm.replace(`?r`, receiver), None)
  }

  def populateSnaps(state: State, node: ast.Node,
                    pcs: InsertionOrderedSet[Term] = InsertionOrderedSet.empty): Unit = {
    whenEnabled { registerParameterCopy(state, node) }
    for (chunk <- state.h.values) {
      chunk match {
        case basicChunk: BasicChunk =>
          def addToSnaps(): Unit = {
            if (!recordHolder(basicChunk, node, state, pcs)) {
              // Two chunks with the same snap may differ in permission amounts. On one path they are the same
              // otherwise, unless the value passes from one chunk to another: when a predicate instance is folded
              // again through another variable, or when a predicate is unfolded whose body is a single resource.
              // The chunk that first held the value on this path stays recorded. If that is a chunk that only an
              // unfolding expression unfolded (recordUnfolding), a chunk of a state now holds the value for the first
              // time: it is not reported, because the two usually differ in the variable that they are reached by.
              val c = snaps(basicChunk.snap)._1
              if (!(c.resourceID == basicChunk.resourceID && c.id == basicChunk.id && c.args == basicChunk.args)
                  && !unfoldedFrom.containsKey(c)) {
                // throw new Exception("problem in populateSnaps")
                System.out.println(c.toString + " != " + basicChunk.toString)
              }
            }
          }
          basicChunk.snap match {
            case Var(SuffixedIdentifier(prefix, _, _), _, _) if prefix.name == "$t" =>
              addToSnaps()
            case Var(SuffixedIdentifier(prefix, _, _), _, _) if prefix.name.contains("$")  =>
              addToSnaps()
            case SortWrapper(wrappedTerm, sort) =>
              addToSnaps()
            case _: First | _: Second | _: Combine =>
              // A part or a combination of snapshots, as a predicate instance holds it. It is not printed as a
              // value: it only tells in which heap a function is applied (`earlierHeap`). One that passes from a
              // chunk to another is therefore not reported.
              if (!snaps.contains(basicChunk.snap)) snaps += basicChunk.snap -> (basicChunk, node)
            case _ =>
          }
        case quantifiedChunk: QuantifiedFieldChunk => whenEnabled {
          recordQuantifiedChunk(quantifiedChunk, node)
          singleLocation(quantifiedChunk).foreach(recordHolder(_, node, state, pcs))
        }
        case _ =>
      }
    }
    for (term <- state.g.termValues.values) {
      if (!varAssignedAfterNode.contains(term)) {
        varAssignedAfterNode += term -> node
      }
    }
  }

  def partitionChunks(chunks: Seq[Chunk]): (Seq[Chunk], Seq[Chunk]) = {
    chunks.partition {
      case basicChunk: BasicChunk =>
        basicChunk.resourceID match {
          case FieldID => true
          case _ => false
        }
      case _ => false
    }
  }

  def diffChunks(previousChunks: Seq[Chunk], currentChunks: Seq[Chunk]): (Seq[Chunk], Seq[Chunk]) = {
    val addedChunks = for (chunk <- currentChunks if !previousChunks.contains(chunk)) yield chunk
    val removedChunks = for (chunk <- previousChunks if !currentChunks.contains(chunk)) yield chunk
    (removedChunks, addedChunks)
  }

  /** What the path conditions `pcs` say about the terms of a permission amount: whether two terms are the same
    * value, and which of two amounts is the smaller one. Only the equalities, inequalities and comparisons that are
    * path conditions themselves are used, and what follows from them by the transitivity of equality and for
    * applications of one function to arguments that they equate. This is less than the prover can show, so a
    * question can have no answer here. */
  private final class KnownFacts(pcs: InsertionOrderedSet[Term]) {
    // the path conditions, and the conjuncts of those that are conjunctions
    private lazy val facts = {
      def conjuncts(term: Term): Seq[Term] = term match {
        case And(terms) => terms.flatMap(conjuncts)
        case _ => Seq(term)
      }
      pcs.iterator.flatMap(conjuncts).toVector
    }
    private lazy val equalities = facts.collect { case Equals(t0, t1) => (t0, t1) }
    private lazy val inequalities = facts.collect { case Not(Equals(t0, t1)) => (t0, t1) }
    // the pairs of amounts of which the first is at most the second
    private lazy val bounds = facts.collect {
      case PermAtMost(p0, p1) => (p0, p1)
      case PermLess(p0, p1) => (p0, p1)
    }
    private val equalTerms = mutable.Map[Term, Set[Term]]()

    /** The terms that the equalities equate with `term`, directly or through other terms. */
    private def equalTo(term: Term): Set[Term] = equalTerms.getOrElseUpdate(term, {
      @tailrec
      def close(known: Set[Term], latest: Set[Term]): Set[Term] =
        if (latest.isEmpty) known
        else {
          val further = equalities.flatMap { case (t0, t1) =>
            (if (latest(t0)) Some(t1) else None) ++ (if (latest(t1)) Some(t0) else None)
          }.filterNot(known).toSet
          close(known ++ further, further)
        }
      close(Set(term), Set(term))
    })

    /** Whether the equalities say that the two terms are the same value. */
    def areEqual(t0: Term, t1: Term): Boolean = t0 == t1 || equalTo(t0)(t1) || ((t0, t1) match {
      case (App(function0, arguments0), App(function1, arguments1)) =>
        function0 == function1 && arguments0.size == arguments1.size &&
          arguments0.zip(arguments1).forall { case (argument0, argument1) => areEqual(argument0, argument1) }
      case _ => false
    })

    private def areDifferent(t0: Term, t1: Term): Boolean = inequalities.exists { case (d0, d1) =>
      (areEqual(d0, t0) && areEqual(d1, t1)) || (areEqual(d0, t1) && areEqual(d1, t0))
    }

    /** Whether `condition`, an equality or a conjunction of equalities, is known to hold. */
    def holds(condition: Term): Boolean = condition match {
      case True => true
      case And(conjuncts) => conjuncts.forall(holds)
      case Equals(t0, t1) => areEqual(t0, t1)
      case _ => false
    }

    /** Whether `condition`, an equality or a conjunction of equalities, is known not to hold. */
    def refutes(condition: Term): Boolean = condition match {
      case False => true
      case And(conjuncts) => conjuncts.exists(refutes)
      case Equals(t0, t1) => areDifferent(t0, t1)
      case _ => false
    }

    /** The fraction that an equality defines `amount` as, e.g. a variable of the source that is assigned one. */
    def fraction(amount: Term): Option[Term] = amount match {
      case _: PermLiteral => None
      case _ => equalTo(amount).collectFirst { case literal: PermLiteral => literal }
    }

    @tailrec
    private def isAtMost(p0: Term, p1: Term): Boolean =
      areEqual(p0, p1) || bounds.exists { case (lower, upper) => areEqual(lower, p0) && areEqual(upper, p1) } ||
        ((p0, p1) match {
          case (fraction0: PermLiteral, fraction1: PermLiteral) => fraction0.literal <= fraction1.literal
          // a part of an amount that is not negative
          case (PermIntDiv(whole, IntLiteral(divisor)), _) =>
            divisor >= 1 && areEqual(whole, p1) && isAtMost(NoPerm, p1)
          case _ => false
        })

    /** The smaller one of two amounts, if it is known which one that is. */
    def least(p0: Term, p1: Term): Option[Term] = PermMin(p0, p1) match {
      case _: PermMin => if (isAtMost(p0, p1)) Some(p0) else if (isAtMost(p1, p0)) Some(p1) else None
      case smaller => Some(smaller) // of two fractions, or of an amount and itself
    }
  }

  // What the path conditions that were asked about last say: the states of a line are printed with one set of them.
  @volatile private var latestKnownFacts: Option[(InsertionOrderedSet[Term], KnownFacts)] = None

  private def knownFacts(pcs: InsertionOrderedSet[Term]): KnownFacts = latestKnownFacts match {
    case Some((latest, facts)) if latest eq pcs => facts
    case _ =>
      val facts = new KnownFacts(pcs)
      latestKnownFacts = Some((pcs, facts))
      facts
  }

  /** Whether `term` only says that one location holds one value: it is `condition ==> v0 == v1` for the values
    * that two chunks of one field or of one predicate hold or held, and `condition` is that the chunks are for the
    * same location, i.e. the equality of their arguments (as far as the path conditions do not equate them
    * anyway), with nothing else but comparisons of permission amounts. A value that several chunks hold counts
    * for each of them. Silicon assumes this for the chunks that can be aliases of the chunk that it reads or takes
    * from. It is printed as e.g.
    * `(&x.f == &y.f) ==> (y.f == x.f)`, or `(p == &x.f) ==> (x.f == *p)` with a pointer. */
  private def isSameLocationFact(term: Term, state: State, pcs: InsertionOrderedSet[Term]): Boolean = term match {
    case Implies(condition, Equals(v0, v1)) =>
      // the chunks that hold a value in the heap of `state`, and the one that held it first
      def holders(value: Term): Seq[BasicChunk] =
        (state.h.values.collect { case chunk: BasicChunk if chunk.snap == value => chunk }.toSeq ++
          firstHolder(value).map(_._1)).distinct
      val conjuncts = condition match {
        case And(terms) => terms
        case _ => Seq(condition)
      }
      val equalities = conjuncts.collect { case Equals(t0, t1) => (t0, t1) }
      lazy val known = knownFacts(pcs)
      def areSameLocationIf(chunk0: BasicChunk, chunk1: BasicChunk): Boolean =
        chunk0.resourceID == chunk1.resourceID && chunk0.id == chunk1.id && chunk0.args.size == chunk1.args.size && {
          val arguments = chunk0.args.zip(chunk1.args)
          equalities.forall { case (t0, t1) =>
            arguments.exists { case (argument0, argument1) =>
              (known.areEqual(t0, argument0) && known.areEqual(t1, argument1)) ||
                (known.areEqual(t0, argument1) && known.areEqual(t1, argument0))
            }
          }
        }
      equalities.nonEmpty &&
        conjuncts.forall {
          case Equals(_, _) | PermLess(_, _) | PermAtMost(_, _) => true
          case _ => false
        } &&
        holders(v0).exists(chunk0 => holders(v1).exists(areSameLocationIf(chunk0, _)))
    case _ => false
  }

  /** The permission amount `amount` of a chunk, with the amounts written out that Silicon has names of its own for.
    * When Silicon takes a part of the permission to a chunk, and the terms alone do not tell that the chunk is the
    * one to take from, the amount that it took is a macro ([[addMacro]]) for `the chunk is that one ? the smaller one
    * of what the chunk has and what is needed : none`, and the chunk has its amount less the macro.
    *
    * A macro is replaced by what it stands for on the path with the conditions `pcs`, if they decide that
    * ([[KnownFacts]]): whether the chunk is that one, and which of the two amounts is the smaller one, for which an
    * amount that they define as a fraction counts as that fraction. The sums, differences and products around the
    * macro are built again, which calculates with the fractions among them: the whole permission from which a half
    * was taken and to which a half was added is the whole permission. A macro that the path conditions do not decide
    * stays as it is, and so does an amount without a macro. */
  private def writtenOut(amount: Term, pcs: InsertionOrderedSet[Term]): Term = {
    lazy val known = knownFacts(pcs)
    def isMacro(term: Term): Boolean = term match {
      case application: App => macros().contains(application)
      case _ => false
    }
    // `amount`, a part of what a macro stands for, without conditions, minima and macros, if they are all decided
    def decided(amount: Term): Option[Term] = amount match {
      case taken: App if isMacro(taken) => decided(macros()(taken))
      case Ite(condition, p0, p1) =>
        if (known.holds(condition)) decided(p0) else if (known.refutes(condition)) decided(p1) else None
      case PermMin(p0, p1) => for (d0 <- decided(p0); d1 <- decided(p1); smaller <- known.least(d0, d1)) yield smaller
      case PermPlus(p0, p1) => for (d0 <- decided(p0); d1 <- decided(p1)) yield PermPlus(d0, d1)
      case PermMinus(p0, p1) => for (d0 <- decided(p0); d1 <- decided(p1)) yield PermMinus(d0, d1)
      case PermTimes(p0, p1) => for (d0 <- decided(p0); d1 <- decided(p1)) yield PermTimes(d0, d1)
      case IntPermTimes(factor, p) => decided(p).map(IntPermTimes(factor, _))
      case PermIntDiv(p, divisor) => decided(p).map(PermIntDiv(_, divisor))
      case PermPermDiv(p0, p1) => for (d0 <- decided(p0); d1 <- decided(p1)) yield PermPermDiv(d0, d1)
      case _ => Some(known.fraction(amount).getOrElse(amount))
    }
    def written(amount: Term): Term = amount match {
      case taken: App if isMacro(taken) => decided(taken).getOrElse(taken)
      case PermPlus(p0, p1) => PermPlus(written(p0), written(p1))
      case PermMinus(p0, p1) => PermMinus(written(p0), written(p1))
      case PermTimes(p0, p1) => PermTimes(written(p0), written(p1))
      case IntPermTimes(factor, p) => IntPermTimes(factor, written(p))
      case PermIntDiv(p, divisor) => PermIntDiv(written(p), divisor)
      case PermPermDiv(p0, p1) => PermPermDiv(written(p0), written(p1))
      case PermMin(p0, p1) => PermMin(written(p0), written(p1))
      case Ite(condition, p0, p1) => Ite(condition, written(p0), written(p1))
      case _ => amount
    }
    if (macros().isEmpty || !amount.existsDefined { case term if isMacro(term) => }) amount else written(amount)
  }

  /** A chunk of a quantified field as a permission of the source ([[formatChunks]]).
    *
    * A chunk for a single location, e.g. one that an assignment made, is `acc(location, amount)`, as a chunk of a
    * field that is not quantified is. A chunk that a quantifier made, `forall x :: c(x) ==> acc(e(x).f, p(x))`, is
    * written as that quantifier: `forall x Int :: (c(x) ==> acc(location, amount))`, with the location of `e(x).f`,
    * e.g. `&s[x]`. Silicon has the chunk's condition and amount for a location `?r`, written with the inverse
    * function of `e`, which gives `x` for `e(x)`, and its image function, which says whether `?r` is an `e(x)`:
    * putting `e(x)` for `?r`, `x` for the inverse function and true for the image function gives them for `x`.
    * Where Silicon has a name for the amount that it took from the chunk ([[addMacro]]), e.g. for an assignment to
    * one of its locations, the amount is told apart by the conditions under which it was taken
    * ([[permissionWhere]]): the chunk for the elements of `s` after `s[1] = v` is
    * `forall k Int :: ((((0 <= k) && (k < len(s))) && (k != 1)) ==> acc(&s[k]))`. The amount is written with
    * the names instead if what they stand for is large ([[expandedSize]]), as after many assignments, or cannot
    * be printed, e.g. because it was taken for a quantifier of a callee, with its own inverse function.
    *
    * The variables that the quantifier binds have their name of the source unless the entry has that name already
    * for something else, and a name of their own if they are a temporary of the encoding or Silicon's `?r`. A chunk
    * whose location cannot be printed is written with the encoding, `{receiver}#field`, as for other chunks. */
  def formatQuantifiedFieldChunk(quantifiedFieldChunk: QuantifiedFieldChunk, state: State, pcs: InsertionOrderedSet[Term]): String =
    Try(formatQuantifiedChunk(quantifiedFieldChunk, state, pcs)).getOrElse("\u22A5")

  private def formatQuantifiedChunk(chunk: QuantifiedFieldChunk, state: State, pcs: InsertionOrderedSet[Term]): String = {
    val written =
      if (expandedSize(chunk.permValue, expansionLimit) <= expansionLimit)
        Some(formatQuantifiedChunk(chunk, expandedMacros(chunk.permValue), state, pcs)).filterNot(_.contains("\uD83E\uDD81"))
      else None
    written.getOrElse(formatQuantifiedChunk(chunk, chunk.permValue, state, pcs))
  }

  /** The number of subterms of a permission amount up to which the macros that it applies are replaced by what they
    * stand for in a heap entry ([[formatQuantifiedChunk]]). */
  private val expansionLimit = 400

  /** The number of subterms that `term` has with its macros replaced by what they stand for ([[addMacro]]), counted
    * as a tree, or `limit + 1` if it has more. It is counted without the replacement: an amount that Silicon took
    * from a chunk stands for a term with the chunk's earlier amount, which can have other such amounts, so that the
    * tree doubles with each. */
  private def expandedSize(term: Term, limit: Int): Int = {
    val sizes = mutable.HashMap[Term, Int]()
    def size(term: Term): Int = sizes.getOrElseUpdate(term, {
      val subterms = term match {
        case application: App if macros().contains(application) => Seq(macros()(application))
        case _ => viper.silicon.state.utils.subterms(term)
      }
      subterms.foldLeft(1)((sum, subterm) => if (sum > limit) sum else math.min(limit + 1, sum + size(subterm)))
    })
    size(term)
  }

  /** A chunk of a quantified field as a permission of the source, with `permission` as its amount for a location
    * `?r` ([[formatQuantifiedFieldChunk]]). */
  private def formatQuantifiedChunk(chunk: QuantifiedFieldChunk, permission: Term, state: State,
                                    pcs: InsertionOrderedSet[Term]): String = {
    val field = chunk.id.name
    def access(location: Term, amount: Term): String = {
      val accessed = Try(formatLocation(location, field, state, pcs)).toOption.flatten.map(pointerTo)
        .getOrElse("{" + location.toString + "}#" + field)
      if (amount == FullPerm) "acc(" + accessed + ")" else "acc(" + accessed + ", " + formatTerm(amount, state, pcs) + ")"
    }
    chunk.singletonRcvr match {
      case Some(receiver) =>
        val (further, amount) = permissionWhere(permission.replace(`?r`, receiver), Nil, state, pcs)
        further match {
          case Some(condition) => "(" + formatTerm(condition, state, pcs) + " ==> " + access(receiver, amount) + ")"
          case None => access(receiver, amount)
        }
      case None =>
        // the variables that the quantifier binds, and the location for them, for which the chunk has `?r`
        val (variables, location, forLocation) = chunk.invs match {
          case Some(inverses) =>
            val variables = inverses.qvarsToInverses.keys.toSeq
            val location = inverses.invertibles.head
            val ofLocation = inverses.qvarsToInversesOf(Seq(location)).toSeq.map { case (variable, inverse) =>
              (inverse: Term) -> (variable: Term)
            }
            val inImage = inverses.qvarsToImages.values.toSeq.map { image =>
              (App(image, inverses.additionalArguments :+ location): Term) -> (True: Term)
            }
            def forLocation(term: Term): Term = term.replace(`?r`, location).replace[Term](Map.from(ofLocation ++ inImage))
            (variables, location, forLocation _)
          case None =>
            (Seq(`?r`), `?r`, (term: Term) => term)
        }
        // While the entry is printed, the variables are placeholders ([[boundPlaceholders]]): then each gets a name
        // that the entry does not have yet.
        val placeholders = boundPlaceholders(variables)
        def bound(term: Term): Term = term.replace(variables, placeholders)
        val condition = bound(forLocation(chunk.condition))
        val (further, amount) = permissionWhere(bound(forLocation(permission)), Seq(condition), state, pcs)
        val text = "(" + formatTerm(further.fold(condition)(And(condition, _)), state, pcs) + " ==> " +
          access(bound(location), amount) + ")"
        // a temporary of the encoding and Silicon's `?r` get a name of their own
        val (declarations, named) = namedBoundVariables(text, variables, placeholders, {
          case Var(SuffixedIdentifier(prefix, _, _), _, _) if !SymbExLogger.isTemporaryName(prefix.name) =>
            variableName(prefix.name)
          case Var(_, sorts.Ref, _) => "p"
          case _ => "i"
        })
        "forall " + declarations.mkString(", ") + " :: " + named
    }
  }

  /** `term` with the macros that it applies replaced by what they stand for ([[addMacro]]). */
  private def expandedMacros(term: Term): Term =
    if (macros().isEmpty) term
    else term.transform { case application: App if macros().contains(application) => expandedMacros(macros()(application)) }()

  /** A permission amount at a location, as Silicon has it for a chunk of a quantified field, where `assumed` holds:
    * the further condition under which it is not none, if it has one, and the amount there. The amount is told
    * apart by the conditions of its conditional parts that the path conditions and `assumed` do not decide, e.g.
    * that the location is the one an assignment took the permission to: if it is one amount where some of them do
    * not hold and none elsewhere, that is the further condition, e.g. `k != 1`. Two locations of elements of one
    * slice or array are the same if their indices are ([[elementOf]]). If the amount cannot be told apart so, it is
    * the conditional amount, without a further condition. */
  private def permissionWhere(amount: Term, assumed: Seq[Term], state: State, pcs: InsertionOrderedSet[Term])
                             : (Option[Term], Term) = {
    val known = knownFacts(pcs)
    def conjuncts(term: Term): Seq[Term] = term match {
      case And(terms) => terms.flatMap(conjuncts)
      case _ => Seq(term)
    }
    val facts = assumed.flatMap(conjuncts).toSet
    // A comparison of two locations of elements of one slice or array is the comparison of their indices. The
    // path conditions can say that it is one slice, e.g. a parameter and the variable of the body that it is
    // copied to.
    def normalized(condition: Term): Term = condition match {
      case Equals(location0, location1) =>
        (elementOf(location0, state), elementOf(location1, state)) match {
          case (Some((indexed0, index0)), Some((indexed1, index1))) if known.areEqual(indexed0, indexed1) =>
            Equals(index0, index1)
          case _ => condition
        }
      case _ => condition
    }
    def decide(condition: Term, cases: Map[Term, Boolean]): Option[Boolean] = normalized(condition) match {
      case True => Some(true)
      case False => Some(false)
      case decided if cases.contains(decided) => cases.get(decided)
      case fact if facts.contains(fact) => Some(true)
      case Not(negated) => decide(negated, cases).map(!_)
      case And(terms) =>
        val decisions = terms.map(decide(_, cases))
        if (decisions.forall(_.contains(true))) Some(true) else if (decisions.contains(Some(false))) Some(false) else None
      case equality @ Equals(_, _) =>
        if (known.holds(equality)) Some(true) else if (known.refutes(equality)) Some(false) else None
      case _ => None
    }
    def evaluated(amount: Term, cases: Map[Term, Boolean]): Term = amount match {
      case Ite(condition, p0, p1) => decide(condition, cases) match {
        case Some(true) => evaluated(p0, cases)
        case Some(false) => evaluated(p1, cases)
        case None => Ite(normalized(condition), evaluated(p0, cases), evaluated(p1, cases))
      }
      case PermMin(p0, p1) =>
        val (e0, e1) = (evaluated(p0, cases), evaluated(p1, cases))
        known.least(e0, e1).getOrElse(PermMin(e0, e1))
      case PermPlus(p0, p1) => PermPlus(evaluated(p0, cases), evaluated(p1, cases))
      case PermMinus(p0, p1) => PermMinus(evaluated(p0, cases), evaluated(p1, cases))
      case PermTimes(p0, p1) => PermTimes(evaluated(p0, cases), evaluated(p1, cases))
      case IntPermTimes(factor, p) => IntPermTimes(factor, evaluated(p, cases))
      case PermIntDiv(p, divisor) => PermIntDiv(evaluated(p, cases), divisor)
      case _ => amount
    }
    def atom(condition: Term): Term = normalized(condition) match {
      case Not(negated) => atom(negated)
      case positive => positive
    }
    val atoms = amount.deepCollect { case Ite(condition, _, _) => condition }
      .filter(decide(_, Map.empty).isEmpty).map(atom).distinct
    if (atoms.isEmpty || atoms.size > 6) (None, evaluated(amount, Map.empty))
    else {
      val cases = atoms.foldLeft(Seq(Map.empty[Term, Boolean])) { (partial, condition) =>
        partial.flatMap(chosen => Seq(chosen + (condition -> false), chosen + (condition -> true)))
      }
      val amounts = cases.map(chosen => chosen -> evaluated(amount, chosen))
      val (some, none) = amounts.partition(_._2 != NoPerm)
      val distinct = some.map(_._2).distinct
      if (amounts.map(_._2).distinct.size == 1) (None, amounts.head._2)
      else if (distinct.size == 1) {
        // the conditions that hold, or do not, wherever the amount is not none, if they tell those cases apart
        val constant = atoms.flatMap { condition =>
          some.map(_._1(condition)).distinct match {
            case Seq(holds) => Some(condition -> holds)
            case _ => None
          }
        }
        if (constant.nonEmpty && none.forall { case (chosen, _) => constant.exists { case (c, holds) => chosen(c) != holds } })
          (Some(And(constant.map { case (condition, holds) => if (holds) condition else Not(condition) })), distinct.head)
        else (None, evaluated(amount, Map.empty))
      }
      else (None, evaluated(amount, Map.empty))
    }
  }

  /** Records a chunk of a quantified field of a state after a node ([[populateSnaps]]): the node after which it was
    * first held, and whether it is the first chunk that held its field value function. */
  private def recordQuantifiedChunk(chunk: QuantifiedFieldChunk, node: ast.Node): Unit = {
    if (!quantifiedChunkFirstHeld.contains(chunk))
      quantifiedChunkFirstHeld.putIfAbsent(chunk, (node, quantifiedChunkRecords.getAndIncrement()))
    valueMapHolders.putIfAbsent(chunk.fvf, chunk)
  }

  /** Silicon summarised the `chunks` of `resource` in the value function `valueMap`, to read a field that has several
    * chunks: where a chunk has permission, the function has the chunk's values. Only fields are recorded. */
  def recordSummary(valueMap: Term, resource: ast.Resource, chunks: Seq[QuantifiedBasicChunk]): Unit = whenEnabled {
    resource match {
      case _: ast.Field => summaries.putIfAbsent(valueMap, chunks.collect { case chunk: QuantifiedFieldChunk => chunk })
      case _ =>
    }
  }

  /** Silicon stored `value` at the location `arguments` of `resource` in a chunk for this location alone, whose field
    * value function is `valueMap`, e.g. for an assignment to a quantified field. The chunk is the only one that holds
    * the value: it is printed as the location ([[formatQuantifiedFieldValue]]). Only fields are recorded. */
  def recordSingletonValue(value: Term, resource: ast.Resource, valueMap: Term, arguments: Seq[Term]): Unit = whenEnabled {
    (resource, arguments) match {
      case (field: ast.Field, Seq(receiver)) => singletonValues.putIfAbsent(value, (field.name, valueMap, receiver))
      case _ =>
    }
  }

  /** A value that no chunk of a field holds, but that Silicon stored at a location of a quantified field
    * ([[recordSingletonValue]]), as the location's value. */
  private def formatSingletonValue(value: Term, state: State, pcs: InsertionOrderedSet[Term]): Option[String] =
    singletonValues.get(value).map { case (field, valueMap, receiver) =>
      formatQuantifiedFieldValue(Lookup(field, valueMap, receiver), field, valueMap, receiver, state, pcs)
    }

  /** Whether the field value function `valueMap` has the values that the heap of `state` holds where Silicon read
    * the field from it, i.e. where the chunks that it was read from had permission. That is so if those chunks are
    * still in the heap as they were: the chunk that held the function first, and all chunks of a summary
    * ([[recordSummary]]). Silicon keeps the function of a chunk that it takes permission from, e.g. for an
    * assignment, and only changes its permission: the function's value at the assigned location is the value
    * before the assignment. Such a chunk is another chunk, and the function's values count as earlier values at
    * all locations, also at those whose values the assignment left as they were. */
  private def isCurrentValueMap(valueMap: Term, state: State): Boolean = {
    lazy val heapChunks = state.h.values.collect { case chunk: QuantifiedFieldChunk => chunk }.toSet
    valueMapHolders.get(valueMap) match {
      case Some(holder) => heapChunks.contains(holder)
      case None => summaries.get(valueMap).exists(chunks => chunks.nonEmpty && chunks.forall(heapChunks.contains))
    }
  }

  /** The node after which the heap had the values of the field value function `valueMap`: after which the chunk that
    * held it first was first held, and after which all chunks of a summary were, i.e. the last of the nodes after
    * which they were first held. None if a chunk was never held after a node. */
  private def valueMapSince(valueMap: Term): Option[ast.Node] = valueMapFirstHeld(valueMap).map(_._1)

  /** [[valueMapSince]], with the number of the record, which orders the records. */
  private def valueMapFirstHeld(valueMap: Term): Option[(ast.Node, Int)] =
    valueMapHolders.get(valueMap).map(Seq(_)).orElse(summaries.get(valueMap)).flatMap { chunks =>
      val firstHeld = chunks.map(quantifiedChunkFirstHeld.get)
      if (firstHeld.nonEmpty && firstHeld.forall(_.isDefined)) Some(firstHeld.flatten.maxBy(_._2)) else None
    }

  /** Whether `term` is a field value function of a chunk of a quantified field, or one that summarises such chunks. */
  private def isValueMap(term: Term): Boolean = valueMapHolders.contains(term) || summaries.contains(term)

  /** A function whose precondition has quantified permissions to a field is applied to a snapshot with field value
    * functions ([[isValueMap]]). If the heap of `state` no longer has the values of one of them
    * ([[isCurrentValueMap]]), the function is applied in an earlier heap, as [[earlierHeap]] tells for other
    * snapshots: Some(Some(node)) if the snapshot consists of field value functions alone, and the heap had all of
    * them after `node`, the last of the nodes after which it had one ([[valueMapFirstHeld]]); Some(None) if that
    * cannot be told, e.g. because the snapshot has parts of other kinds. None if the heap of `state` has the values
    * of all of them. */
  private def earlierQuantifiedHeap(snapshot: Term, state: State): Option[Option[ast.Node]] = {
    val parts = snapshotParts(snapshot)
    if (!parts.exists(part => isValueMap(part) && !isCurrentValueMap(part, state))) None
    else if (!parts.forall(isValueMap)) Some(None)
    else {
      val firstHeld = parts.map(valueMapFirstHeld)
      Some(if (firstHeld.forall(_.isDefined)) Some(firstHeld.flatten.maxBy(_._2)._1) else None)
    }
  }

  /** The value of a quantified field at a location, as Silicon reads it from a field value function:
    * `Lookup(field, valueMap, at)`. It is the location as an expression of the source ([[formatLocation]]), which
    * stands for the value at the location, if the heap of `state` still has the function's values
    * ([[isCurrentValueMap]]). Otherwise it is the value that the location had after the node after which the heap
    * had them ([[valueMapSince]]), and it gets a name, which is defined at that node, as other earlier values do.
    * It is marked unknown if the location cannot be printed, and if it is an earlier value at a location that is
    * written with a variable that a quantifier binds, which has no value outside of the quantifier. */
  private def formatQuantifiedFieldValue(lookup: Term, field: String, valueMap: Term, at: Term, state: State,
                                         pcs: InsertionOrderedSet[Term]): String = {
    val unknown = "🦁" + lookup.toString + "🦁" // HIC SUNT LEONES
    Try(formatLocation(at, field, state, pcs)).toOption.flatten match {
      case Some(location) if isCurrentValueMap(valueMap, state) => location
      case Some(location) if !at.existsDefined { case Var(_: SimpleIdentifier, _, _) => } =>
        valueMapSince(valueMap).map(toVarWithPosition(location, _)).getOrElse(unknown)
      case _ => unknown
    }
  }

  /** The chunks as permissions. The permission to a location is written with a pointer to the location, as in the
    * source: `acc(&x)` for a variable, `acc(&n.f)` for a field of a struct, and `acc(p)` for the target of the
    * pointer `p` ([[pointerTo]]). A chunk of a field for which the source has no expression is `acc({receiver}#field)`,
    * and an instance of a predicate is `P(...)`. Any other amount than a full permission is added: `acc(p, 1/2)`,
    * with the amounts written out that Silicon has names of its own for ([[writtenOut]]). */
  def formatChunks(chunks: Seq[Chunk], state: State, pcs: InsertionOrderedSet[Term]): Seq[String] = {
    chunks.map {
      case basicChunk: BasicChunk =>
        val accessed = basicChunk.resourceID match {
          case FieldID =>
            formatFieldLocation(basicChunk, state, pcs).map(pointerTo).getOrElse(formatEncodedField(basicChunk))
          case _ => formatBasicChunk(basicChunk, state, pcs)
        }
        val amount = writtenOut(basicChunk.perm, pcs)
        if (amount == FullPerm) {
          basicChunk.resourceID match {
            case FieldID => "acc(" + accessed + ")"
            case PredicateID => accessed
          }
        } else {
          "acc(" + accessed + ", " + formatTerm(amount, state, pcs) + ")"
        }
      case quantifiedFieldChunk: QuantifiedFieldChunk =>
        formatQuantifiedFieldChunk(quantifiedFieldChunk, state, pcs)
      case _ => "\u22A5"
    }
  }

  // special identifier created by Silicon when evaluating let expressions
  def isLetvar(id: Identifier): Boolean =
    id match {
      case SuffixedIdentifier(prefix, _, _) if prefix.name == "letvar" => true
      case _ => false
    }

  /** The sort of the predicate instances that Viper's termination plugin uses for a measure `decreases P(args)`:
    * it stores the instance of a method's measure in a variable of this sort, `P_<hash> == PI_P(args)`, and relates
    * the instances of calls to it with `nestedPredicates`. None of this is source code. */
  private val predicateInstanceSort = sorts.UserSort(Identifier("PredicateInstance"))

  /** Whether `term` mentions a predicate instance of the termination plugin ([[predicateInstanceSort]]). */
  private def mentionsPredicateInstance(term: Term): Boolean =
    term.existsDefined { case t if t.sort == predicateInstanceSort => }

  /** Whether `term` applies the function with which Silicon states that the precondition of a function holds for
    * its arguments, `f%precondition`: Silicon assumes one for each application of `f` that it evaluates, and for an
    * application in a quantifier it assumes a quantifier of its own that states it. None of this is source code. */
  private def appliesPrecondition(term: Term): Boolean =
    term.existsDefined { case App(function, _) if function.id.name.endsWith("%precondition") => }

  /** The name of the fresh amount that Silicon gives a permission that is written as a wildcard (`freshARP`). */
  private val wildcardAmount = "$k"

  /** Whether `term` mentions the amount of a wildcard ([[wildcardAmount]]). Silicon states facts of its own about such
    * an amount, e.g. that it is positive, and the source cannot write them: Gobra's wildcard `_` only stands for the
    * amount of an access. */
  private def mentionsWildcardAmount(term: Term): Boolean =
    term.existsDefined { case Var(SuffixedIdentifier(prefix, _, _), _, _) if prefix.name == wildcardAmount => }

  def isPCVisible(term: Term, state: State, pcs: InsertionOrderedSet[Term]): Boolean = {
    !termsToIgnore(term) && !mentionsPredicateInstance(term) && !appliesPrecondition(term) &&
      !mentionsWildcardAmount(term) && (
    term match {
      case App(app, _) =>
        !app.id.name.endsWith("%trigger") && !app.id.name.startsWith("joined_unfolding") && !isLetvar(app.id)
      case Combine(_, _) => false
      case First(_) => false
      case Second(_) => false
      case Var(SuffixedIdentifier(prefix, _, _), _, _) if prefix.name == "$t" =>
        firstHolder(term).isDefined || singletonValues.contains(term)
      case Var(SuffixedIdentifier(prefix, _, _), _, _) => true
      case SortWrapper(_, _) => firstHolder(term).isDefined
      case Null => true
      case True => true
      case False => true
      case IntLiteral(_) => true
      case Plus(p0, p1) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case Minus(p0, p1) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case Times(p0, p1) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case Div(p0, p1) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case Mod(p0, p1) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case Ite(p0, p1, p2) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs) && isPCVisible(p2, state, pcs)
      case BuiltinEquals(p0, p1) =>
        // Do not display "trivial" equivalences where a term is compared against itself. A copy that leaves its
        // variable of the source as it is defines one: what was copied is printed as the value of the copy.
        copyOf(p0, pcs).getOrElse(p0) != copyOf(p1, pcs).getOrElse(p1) &&
          isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case CustomEquals(p0, p1) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case Less(p0, p1) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case AtMost(p0, p1) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case Greater(p0, p1) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case AtLeast(p0, p1) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case PermLess(p0, p1) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case PermAtMost(p0, p1) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case Not(p) => isPCVisible(p, state, pcs)
      case Or(ts) => ts.map(isPCVisible(_, state, pcs)).reduce((x, y) => x && y)
      case And(ts) => ts.map(isPCVisible(_, state, pcs)).reduce((x, y) => x && y)
      case Implies(p0, p1) => isPCVisible(p0, state, pcs) && isPCVisible(p1, state, pcs)
      case Lookup(_, valueMap, at) =>
        // Silicon reads a quantified field that has several chunks from a summary of them ([[recordSummary]]): at
        // the location of a chunk for that location alone ([[singleLocation]]), it is the value that the chunk holds
        !summaries.get(valueMap).exists(_.exists { chunk =>
          chunk.singletonRcvr.contains(at) && termsToIgnore(chunk.valueAt(at))
        })
      case _ => true
    } )
  }

  def formatPCs(previousPCs: InsertionOrderedSet[Term], currentPCs: InsertionOrderedSet[Term], state: State): Seq[String] = {
    val addedPCs = for (aPC <- currentPCs if !previousPCs.contains(aPC)) yield aPC
    addedPCs.filter(pc => isPCVisible(pc, state, currentPCs) && !isSameLocationFact(pc, state, currentPCs))
      .map(formatTerm(_, state, currentPCs)).toSeq
  }

  import SourceAnnotation._

  /** `source`, the text of the file that declares this logger's member, with comments added after the line that
    * opens the body of the member and after every line at which a logged statement of the member ends. Two kinds
    * of states are logged, if their line is one of the member's file. The state in which the body starts
    * ([[BeginRecord]]), i.e. the one that the precondition gives, is logged at the line at which the source opens
    * the body ([[bodyStartLine]]): for a function of Go, the line of its opening brace. The states after
    * statements ([[AfterExecuteRecord]]) are logged at the lines at which the statements end: of those, only the
    * ones that [[SymbExLogger.isRecordLogged]] accepts (all of them if no front end has set it). No state is logged
    * above the line that opens the body: a statement that ends there, e.g. the copy of a receiver in a signature
    * that spans several lines, is logged at that line. The chunks of both kinds of states are recorded as the
    * holders of their values ([[populateSnaps]]): for the state in which the body starts, with the statement that
    * opens the body ([[bodyStartNode]]), so that a value which that state holds is named at that line.
    *
    * Two comments show the state of a line, each on a line of its own after that line. They are indented like the
    * line, or like the next line with text if that one is indented more, as the first line of a body is after the
    * line that opens the body. They are written like an assertion of the source, as a conjunction
    * ([[conjunction]]):
    * {{{
    *   // permissions held: acc(&c.value) && list(n)
    *   // path conditions added: 0 <= c.value && c.value <= x
    * }}}
    * The first one has all chunks of the heap ([[formatChunks]]), and the second one the path conditions that were
    * added since the logged state before it ([[formatPCs]]), which for the first logged state are all path
    * conditions: for the state in which the body starts, those of the precondition. `true`, the conjunction of
    * nothing, stands for a heap without chunks, and for no added path conditions. Consecutive logged states of the
    * same line are shown as one state, the last of them: those after several statements that end at the line, and
    * also the state in which the body starts and the one after a statement that ends at the line that opens it.
    *
    * An error that the verification reports ([[reportedErrors]]) is logged at the line at which it is, i.e. at
    * which its position ends, also if that line is above the one that opens the body, as the line of a
    * postcondition is. A comment with the message of the error ([[ErrorRecord.toSimpleString]]) follows the line,
    * and then the two comments of the state in which the error was reported, after those of the states that are
    * logged at the line:
    * {{{
    *   // ERROR: Assert might fail. Assertion x > 0 might not hold. (file.gobra@4.9--4.14)
    *   // permissions held: acc(&c.value)
    *   // path conditions added: c.value == x
    * }}}
    * The state of an error is shown by itself, without the condition of its path. What it adds are the path
    * conditions since the logged state before it on its path, which are not shown again for a state after it.
    *
    * A chunk of a field is shown as the permission to the location that it is for, written as in the source with a
    * pointer to the location: `acc(&n.f)` for a field of a struct and, with a front end that reports them
    * ([[SymbExLogger.isPointerTarget]], [[SymbExLogger.variableRole]]), `acc(p)` for the target of a pointer and
    * `acc(&x)` for a variable whose address the encoding has. In a path condition, the location itself (`n.f`, `*p`,
    * `x`) stands for the value that it holds, and its address is `&location`. Other chunks of fields are shown by
    * their encoding, as `acc({receiver}#field)`.
    *
    * A chunk with another amount than the whole permission has the amount as a second argument: `acc(&n.f, 1/2)`.
    * If Silicon took a part of the permission to a chunk without telling by the terms alone that the chunk is the
    * one to take from, it has a name of its own for the amount that it took. The amount that is left is calculated
    * if the path conditions decide what was taken ([[writtenOut]]), and is shown with that name otherwise.
    *
    * An instance of a predicate and an application of a function are written as the source applies them:
    * `name(arguments)`, or `receiver.name(arguments)` if the front end reports that the first argument is a receiver
    * ([[SymbExLogger.hasReceiver]]), e.g. `c.Mem()` and `c.View()` for a predicate and a pure method of Gobra.
    * Where Gobra's encoding has a value of the source in a value of an interface type, the value is shown, as the
    * source converts it where an interface type is expected.
    *
    * A front end can encode a parameter or a result of the source as two variables: the one of the Viper member, and
    * a variable of the body that the source assigns in its place, as Gobra does for those that have a name. The name
    * of the source variable then stands for what the variable of the body has. A parameter of the member is shown as
    * the value that this variable got from it ([[copyOf]]): by the name while the variable has that value, and
    * by a name for an earlier value once the variable is assigned, which the line of the parameter defines. An
    * assignment of a variable to itself, as Gobra's encoding has it for `return res`, is not shown and does not
    * make the value of the variable an earlier one ([[registerSelfAssignment]]). What a
    * result of the member has before the body assigns it is not shown ([[ignoreInitialResults]]). What its variable
    * of the body has when it is declared is shown, e.g. the zero value of a named result in Go. A result that the
    * source does not name is shown as `result`, or as `result0`, `result1`, ... if the member has several results
    * ([[unnamedResultName]]).
    *
    * Not all added path conditions are shown: those that are not printed as source code are left out, i.e. those
    * with a term that the formatters mark as not printable, with an encoded name of the Viper program or of
    * Silicon, with `old(x)`, or with a name that [[auxiliaryAssigns]] defines by such text. So are those that are
    * printed as the comparison of a text with itself, and those that only say that one location holds one value,
    * e.g. `(&x.f == &y.f) ==> (y.f == x.f)` ([[isSameLocationFact]]). The heap is always shown completely.
    *
    * If the symbolic execution reaches a line on several paths, e.g. after it branched to unfold or fold a
    * predicate, each of the two comments guards what it shows for the paths by the condition of the branch point at
    * which the paths part: `condition ? (list(n.next) && acc(&n.val)) : acc(&n.val)`, nested for further branch
    * points. The condition is printed in the first logged state on its path. Paths for which a comment
    * shows the same are shown as one in that comment, without a condition: e.g. the heap is shown once if the paths
    * only differ in the path conditions that they added. What a comment shows for states that are logged one
    * after the other on the same path, but not consecutively, is separated by `, then`, unless it is the same for
    * all of them.
    *
    * After that, the statements of [[auxiliaryAssigns]] are added in a comment at the end of the lines that they are
    * recorded for: they define the names that the states use for values that no variable or field holds any more.
    * A function that reads the heap has such a name for its value in an earlier heap, `name = f(arguments)` at the
    * line after which the heap first held what the function read ([[earlierHeap]]): in a state, `f(arguments)`
    * itself is always the value in the heap of that state.
    * A value that no chunk of a state held, because only an `unfolding` expression looked at it in an instance of a
    * predicate, is named after its location in the instance, `name = unfolding P(arguments) in location`, at the
    * line after which the heap first held the instance with that content ([[recordUnfolding]]).
    * The definition of a name is left out if no state that is shown uses the name, and no definition that is added.
    *
    * The comments of the states add lines, so the result cannot be annotated with the log of another member, which
    * refers to the lines of `source`: [[SymbExLogger.annotateSource]] adds the comments of several logs at once.
    */
  def annotateSource(source: String): String = SymbExLogger.annotateSource(source, Seq(this))

  /** The comments that [[annotateSource]] adds to a source with `lineCount` lines, by the numbers of the lines. */
  private[logger] def sourceComments(lineCount: Int): immutable.Map[Int, LineComments] = {
    pathEnd.holders = snaps // the symbolic execution is over: so is the stretch of the path that was executed last
    val nodes = annotationNodes(logRecords, InsertionOrderedSet.empty, bodyStartLine, reportedErrors(logRecords))
    val annotatedLines = visits(nodes).map(_.line).toVector.distinct.sorted
    val states = annotatedLines.map { line =>
      val reached = atLine(nodes, line)
      // each error with its own state, after the states of the line
      val errors = for (visit <- visits(nodes) if visit.line == line; error <- visit.error.toSeq;
                        comment <- (errorLabel + error.toSimpleString.trim) +: stateComments(Seq(visit))) yield comment
      line -> (Option.when(reached.nonEmpty)(reached).toSeq.flatMap(stateComments) ++ errors)
    }.filter { case (line, _) => 1 <= line && line <= lineCount }.toMap
    // Printing the states has recorded the definitions of the names that they use for earlier values.
    val definitions = auxiliaryAssignsFor(states.values.flatten.filterNot(_.startsWith(errorLabel)))
    (states.keySet ++ definitions.keySet).map { line =>
      line -> LineComments(states.getOrElse(line, Seq.empty), definitions.get(line))
    }.toMap
  }

  private val errorLabel = "ERROR: "

  /** The two comments that show the logged states `reached`: the heap, and the added path conditions. */
  private def stateComments(reached: Seq[Node]): Seq[String] = Seq(
    "permissions held: " + renderSequence(reached, heldPermissions).text,
    "path conditions added: " + renderSequence(reached, addedPathConditions).text)

  /** The error of the verification that the error of `record` is, if the verification reports it: the one that the
    * front end finds among the errors of the verification ([[SymbExLogger.reportedError]]). Without a front end, it
    * is the logged error itself, unless an attempt logged it that Silicon repeats: Silicon first tries an action
    * that can fail for a heap that is not consolidated, and tries it again in the consolidated state if it failed. */
  private def reported(record: ErrorRecord): Option[VerificationError] =
    if (record.state == null) None
    else SymbExLogger.reportedError match {
      case Some(find) => find(record.error)
      case None => Option.when(record.state.isLastRetry)(record.error)
    }

  /** The logged errors among `records` and in the branches of their branch points that are shown, each with the
    * error of the verification that it is ([[reported]]). Several of them can be the same error of the verification:
    * Silicon logs an error again when it repeats the action that failed, and the action fails again. The last of
    * them is shown, the one in whose state the action failed for the verification. */
  private def reportedErrors(records: Seq[SymbolicRecord]): immutable.Map[ErrorRecord, VerificationError] = {
    def logged(records: Seq[SymbolicRecord]): Seq[ErrorRecord] = records.flatMap {
      case error: ErrorRecord => Seq(error)
      case branching: BranchingRecord => branching.getBranches.flatMap(logged)
      case _ => Seq.empty
    }
    logged(records).flatMap(record => reported(record).map(record -> _))
      .foldLeft(Vector.empty[(ErrorRecord, VerificationError)]) { case (last, error) =>
        last.filterNot(_._2 eq error._2) :+ error
      }.toMap
  }

  /** The statements of [[auxiliaryAssigns]] to add to their lines, joined for each line. A statement that defines a
    * name (`name = expression`) is only added if a reader needs it: if `stateComments`, the comments that show
    * states, use the name, or if the definition of another name that is added does. The other definitions were
    * recorded when path conditions were printed that are then left out. A statement that does not define a name is
    * always added. */
  private def auxiliaryAssignsFor(stateComments: Iterable[String]): immutable.Map[Int, String] = {
    def definedName(assign: String): Option[String] = definition(assign).map(_._1)
    val definitions = auxiliaryAssigns.values.flatten.toVector.flatMap(assign => definedName(assign).map(_ -> assign))
    @tailrec
    def close(used: Set[String]): Set[String] = {
      val further = definitions.collect {
        case (name, definition) if used(name) => identifier.findAllIn(definition).filterNot(used)
      }.flatten
      if (further.isEmpty) used else close(used ++ further)
    }
    val used = close(stateComments.iterator.flatMap(identifier.findAllIn(_)).toSet)
    auxiliaryAssigns.iterator.flatMap { case (line, assigns) =>
      val needed = assigns.iterator.filter(definedName(_).forall(used)).toVector
      Option.when(needed.nonEmpty)(line.intValue -> needed.mkString("; "))
    }.toMap
  }

  /** The logged states among `records` and in the branches of their branch points: the state in which the body of
    * the member starts, at the line `opening` that opens the body, the states after the logged statements, and the
    * states in which errors were reported (`errors`, [[reportedErrors]]), at the lines at which the errors are.
    * `previousPCs` are the path conditions of the logged state before `records` (none before the first one). */
  private def annotationNodes(records: Seq[SymbolicRecord], previousPCs: InsertionOrderedSet[Term],
                              opening: Option[Int],
                              errors: immutable.Map[ErrorRecord, VerificationError]): Vector[Node] = {
    var previous = previousPCs
    var nodes = Vector.empty[Node]
    def visit(at: Option[Int], record: DataRecord, state: State): Unit = at.foreach { line =>
      val reached = Visit(line, record, state, previous)
      nodes = nodes.lastOption match {
        // Consecutive states of a line are shown as one: the path conditions that the earlier ones added are shown
        // with the last one. The state of an error is always shown, with the error.
        case Some(earlier@Visit(`line`, _, _, pcsBefore)) if earlier.error.isEmpty && reached.error.isEmpty =>
          nodes.init :+ reached.copy(previousPCs = pcsBefore)
        case _ => nodes :+ reached
      }
      previous = pathConditions(record)
    }
    records.foreach {
      case begin: BeginRecord if begin.state != null => visit(opening, begin, begin.state)
      case record: AfterExecuteRecord if SymbExLogger.isRecordLogged.forall(_(record)) =>
        // a statement that ends above the line that opens the body is shown at that line
        visit(lastLine(record.value).map(line => opening.fold(line)(_ max line)), record, record.state)
      case error: ErrorRecord =>
        errors.get(error).foreach(found => visit(lineOf(found.pos, atEnd = true), error, error.state))
      case branching: BranchingRecord =>
        // Every branch continues after the logged state before the branch point. So do the records after the
        // branch point: if there are any, the branches were joined, and none of them is their predecessor.
        val branches = branching.getBranches.map(annotationNodes(_, previous, opening, errors))
        if (branches.exists(_.nonEmpty)) nodes :+= Fork(branching.condition, branches)
      case _ =>
    }
    nodes
  }

  private def pathConditions(record: DataRecord): InsertionOrderedSet[Term] =
    Option(record.pcs).getOrElse(InsertionOrderedSet.empty)

  /** The line at which `node` ends, if it is a line of the file that declares this logger's member: the state
    * after a statement that spans several lines is shown at its last line. */
  private def lastLine(node: ast.Node): Option[Int] = node match {
    case positioned: ast.Positioned => lineOf(positioned.pos, atEnd = true)
    case _ => None
  }

  /** The statement that starts where the source opens the body of this logger's member, if the member is a method:
    * the one that a front end names ([[SymbExLogger.bodyStart]]), and without a front end the body of the Viper
    * method. */
  private def bodyStartNode: Option[ast.Stmt] = member match {
    case method: ast.Method => SymbExLogger.bodyStart.fold[Option[ast.Stmt]](method.body)(_(method))
    case _ => None
  }

  /** The line at which the source opens the body of this logger's member ([[bodyStartNode]]), if it is a line of
    * the file that declares the member. */
  private def bodyStartLine: Option[Int] = bodyStartNode.flatMap(node => lineOf(node.pos, atEnd = false))

  /** The line at which `position` ends (`atEnd`) or starts, if it is a line of the file that declares this
    * logger's member. */
  private def lineOf(position: ast.Position, atEnd: Boolean): Option[Int] = {
    val memberFile = Option(member).map(_.pos).collect { case position: ast.AbstractSourcePosition => position.file }
    position match {
      case source: ast.AbstractSourcePosition =>
        val end = source.end.getOrElse(source.start)
        // An end position is exclusive: at the start of a line, the node has ended on the line before.
        val lastLine = if (end.column <= 1 && end.line > source.start.line) end.line - 1 else end.line
        Option.when(memberFile.forall(_ == source.file))(if (atEnd) lastLine else source.start.line)
      case other: ast.HasLineColumn => Some(other.line)
      case _ => None
    }
  }

  private def visits(nodes: Seq[Node]): Iterator[Visit] = nodes.iterator.flatMap {
    case visit: Visit => Iterator.single(visit)
    case Fork(_, branches) => branches.iterator.flatMap(visits)
  }

  /** The logged states among `nodes` that are shown at `line`, with the branch points that lead to them: all but
    * the states of errors, which are shown with their errors. */
  private def atLine(nodes: Seq[Node], line: Int): Vector[Node] = nodes.iterator.flatMap {
    case visit: Visit => Option.when(visit.line == line && visit.error.isEmpty)(visit)
    case Fork(condition, branches) =>
      val branchesAtLine = branches.map(atLine(_, line))
      Option.when(branchesAtLine.exists(_.nonEmpty))(Fork(condition, branchesAtLine))
  }.toVector

  /** What a comment shows for `nodes`: `state` is what it shows of a logged state. */
  private def renderSequence(nodes: Seq[Node], state: Visit => Rendering): Rendering =
    nodes.map(renderNode(_, state)) match {
      case Seq(only) => only
      case several if several.distinct.size == 1 => several.head
      case several => Rendering(several.map(_.embedded).mkString(", then "), isAtomic = false)
    }

  private def renderNode(node: Node, state: Visit => Rendering): Rendering = node match {
    case visit: Visit => state(visit)
    case Fork(condition, branches) =>
      // The branches with statements at the line, each with the condition under which it is taken, if known.
      val conditionalBranches = condition match {
        // The second branch is taken when the condition does not hold: it comes last, without a condition.
        case Some(c) if branches.size == 2 => Vector((Some(c), branches(0)), (None, branches(1)))
        case _ => branches.map(edgeCondition)
      }
      val alternatives = conditionalBranches.collect {
        case (branchCondition, branch) if branch.nonEmpty => (branchCondition, branch, renderSequence(branch, state))
      }
      if (alternatives.map(_._3.text).distinct.size == 1) {
        // a single path, or paths for which the comment shows the same: no condition is needed to tell them apart
        alternatives.head._3
      } else {
        // The last alternative is the one that is left when the conditions of the others do not hold.
        val guarded = alternatives.init.map { case (branchCondition, branch, rendering) =>
          formatCondition(branchCondition, branch) + " ? " + rendering.embedded + " : "
        }
        Rendering(guarded.mkString + alternatives.last._3.embedded, isAtomic = false)
      }
  }

  /** A branch of a branch point without a condition follows an edge of the control flow graph. If the edge is
    * conditional, the branch consists of a branch point for the edge's condition, of which one branch has all the
    * statements: the condition under which the branch is taken, and these statements. */
  private def edgeCondition(branch: Seq[Node]): (Option[Term], Seq[Node]) = branch match {
    case Seq(Fork(Some(condition), Seq(taken, Seq()))) => (Some(condition), taken)
    case Seq(Fork(Some(condition), Seq(Seq(), taken))) => (Try(Not(condition)).toOption, taken)
    case _ => (None, branch)
  }

  /** `condition` in the first logged state of `branch`, the branch that is taken if it holds. */
  private def formatCondition(condition: Option[Term], branch: Seq[Node]): String = {
    val formatted = for {
      term <- condition
      visit <- visits(branch).nextOption()
    } yield withSnapsOf(visit.record) {
      Try(formatTerm(term, visit.state, pathConditions(visit.record))).getOrElse("🦁" + term + "🦁")
    }
    formatted.getOrElse("🦁?🦁") // HIC SUNT LEONES
  }

  /** Evaluates `format` with the holders of snapshots on the path of `record`: those that were recorded up to it
    * as `snaps`, and those that were recorded after it for values that no chunk held before. */
  private def withSnapsOf[A](record: DataRecord)(format: => A): A = {
    val (currentSnaps, currentLaterSnaps) = (snaps, laterSnaps)
    snapsAtRecord.get(record.id).foreach { case (holders, end) =>
      snaps = holders
      laterSnaps = end.holders
    }
    try format finally {
      snaps = currentSnaps
      laterSnaps = currentLaterSnaps
    }
  }

  /** A part of the state of `visit`: the conjunction of what `format` prints of it. */
  private def renderState(visit: Visit)(format: (State, InsertionOrderedSet[Term]) => Seq[String]): Rendering =
    // A chunk or path condition that cannot be printed must not cost the comments of all other lines.
    withSnapsOf(visit.record)(Try(format(visit.state, pathConditions(visit.record)))) match {
      case Success(conjuncts) => conjunction(conjuncts)
      case Failure(exception) => Rendering(s"<not printable: $exception>", isAtomic = true)
    }

  private def heldPermissions(visit: Visit): Rendering =
    renderState(visit)((state, pcs) => formatChunks(state.h.values.toSeq, state, pcs))

  private def addedPathConditions(visit: Visit): Rendering =
    renderState(visit)((state, pcs) => readable(formatPCs(visit.previousPCs, pcs, state)))

  /** Text that the formatters print for what they have no source code for: the markers that [[formatTerm]] puts
    * around terms that it cannot print, the encoded names of the Viper program and of Silicon's symbols (as in
    * `Intint32$$$$_E_$$$`, `slen[Int](a)` and `x@1@01`), `old(x)` for an earlier value of `x` that has no name, and
    * a field of a struct that is selected by its position, `x.#0`, because its name is not known. */
  private val notSourceCode = """\$|\b\w+\[[^()]*\]\(|@\d+@\d+|🦁|🐉|\bold\(|\.#\d""".r

  private val identifier = """[\p{L}\p{Nd}_]+""".r

  /** The name that a statement of [[auxiliaryAssigns]] defines, with the expression that defines it: the statement
    * is `name = expression`, or `_, name = expression` with `_` for each other result of a call
    * ([[formatUnheldResult]]). None for any other statement. */
  private def definition(assign: String): Option[(String, String)] = {
    val separator = assign.indexOf(" = ")
    if (separator < 0) None
    else assign.substring(0, separator).split(", ").filterNot(_ == "_") match {
      case Array(name) if identifier.matches(name) => Some((name, assign.substring(separator + " = ".length)))
      case _ => None
    }
  }

  /** The names that [[auxiliaryAssigns]] defines by text that is not source code, directly or through other such
    * names: the name that [[toVarWithPosition]] gives to an earlier value is as unreadable as the expression that
    * it stands for, e.g. the earlier value of a heap location that is printed as `{p@1@01}#Intint$$$$_E_$$$`. */
  private def namesWithoutSourceCode: Set[String] = {
    val definitions = auxiliaryAssigns.values.flatten.toVector.flatMap(definition)
    @tailrec
    def close(names: Set[String]): Set[String] = {
      val further = definitions.collect {
        case (name, expression) if !names(name) && !isSourceCode(expression, names) => name
      }
      if (further.isEmpty) names else close(names ++ further)
    }
    close(Set.empty)
  }

  private def isSourceCode(text: String, namesWithoutSourceCode: Set[String]): Boolean =
    notSourceCode.findFirstIn(text).isEmpty &&
      (namesWithoutSourceCode.isEmpty || !identifier.findAllIn(text).exists(namesWithoutSourceCode))

  /** The path conditions among `pathConditions`, as printed by [[formatPCs]], that tell a reader of the source
    * something: those that consist of source code and do not compare a text with itself. */
  private def readable(pathConditions: Seq[String]): Seq[String] = {
    // Printing the path conditions has recorded the definitions of the names in them.
    val unreadableNames = namesWithoutSourceCode
    pathConditions.filter(pathCondition => isSourceCode(pathCondition, unreadableNames) && !comparesWithItself(pathCondition))
  }

  /** Whether a path condition is printed as an equality of two identical texts, such as `(n == n)` for a parameter
    * and the local copy that it is assigned to, which both have the parameter's name: it says nothing. */
  private def comparesWithItself(pathCondition: String): Boolean =
    pathCondition.length > 2 && pathCondition.head == '(' && pathCondition.last == ')' && {
      val equality = pathCondition.substring(1, pathCondition.length - 1)
      outsideBrackets(equality, " == ") match {
        case Seq(index) => equality.substring(0, index) == equality.substring(index + " == ".length)
        case _ => false
      }
    }

  def populateWhileLoops(stmts: Seq[ast.Stmt]): Unit = {
    for (stmt <- stmts) {
      stmt match {
        case ast.NewStmt(lhs, fields) =>
        case _: ast.AbstractAssign =>
        case ast.MethodCall(methodName, args, targets) =>
        case ast.Exhale(exp) =>
        case ast.Inhale(exp) =>
        case ast.Assert(exp) =>
        case ast.Assume(exp) =>
        case ast.Fold(acc) =>
        case ast.Unfold(acc) =>
        case ast.Package(wand, proofScript) =>
        case ast.Apply(exp) =>
        case ast.Seqn(ss, scopedDecls) =>
          populateWhileLoops(ss)
        case ast.If(cond, thn, els) =>
          populateWhileLoops(thn.ss)
          populateWhileLoops(els.ss)
        case ast.While(cond, invs, body) =>
          assert(invs.nonEmpty)
          whileLoops += invs.head -> stmt
        case ast.Label(name, invs) =>
        case ast.Goto(target) =>
        case ast.LocalVarDeclStmt(decl) =>
        case _: ast.ExtensionStmt =>
      }
    }
  }

  def resetMaps(): Unit = {
    snaps = immutable.VectorMap.empty
    laterSnaps = immutable.VectorMap.empty
    pathEnd = new PathEnd
    snapsAtBranchPoint.clear()
    snapsOfEarlierBranches.clear()
    snapsAtRecord.clear()
    unfoldedFrom.clear()
    latestKnownFacts = None
    valueMapHolders.clear()
    quantifiedChunkFirstHeld.clear()
    summaries.clear()
    singletonValues.clear()
    lastNode = member
    freshTerms.clear()
    functionApps.clear()
    variableNames.clear()
    variableTypes.clear()
    addressVariables.clear()
    callResults.clear()
    unheldResultNames.clear()
    copies.clear()
    resultVariables.clear()
    unnamedResults.clear()
    predicateNames.clear()
    whileLoops.clear()
    registerVariables(member)
    registerUnnamedResults()
    registerResultVariables()
  }

  SymbExLogger.loggers += this -> ()
}

case object NoopMemberSymbExLog extends MemberSymbExLogger(null, null, null) {
  override protected def logRecords: Seq[SymbolicRecord] = Vector.empty
  override def appendDataRecord(r: DataRecord): Unit = {}
  override def appendScopingRecord(r: ScopingRecord, ignoreBranchingStack: Boolean): Unit = {}
  override def appendBranchingRecord(r: BranchingRecord): Unit = {}
  override def markBranchReachable(uidBranchPoint: Int): Unit = {}
  override def doSwitchToNextBranch(uidBranchPoint: Int): Unit = {}
  override def doEndBranchPoint(uidBranchPoint: Int): Unit = {}

  override def whenEnabled(f: => Unit): Unit = {}

  override def openMemberScope(): Unit = {}
  override def openScope(s: DataRecord): Int = 0
  override def insertBranchPoint(possibleBranchesCount: Int, condition: Option[Term] = None, conditionExp: Option[Exp] = None): Int = 0
  override def markReachable(uidBranchPoint: Int): Unit = {}
  override def closeScope(n: Int): Unit = {}
  override def closeMemberScope(): Unit = {}
  override def setSMTQuery(query: Term): Unit = {}
  override def discardSMTQuery(): Unit = {}
}

class MemberSymbExLog(rootLog: SymbExLogger[MemberSymbExLog],
                      logConfig: LogConfig,
                      member: ast.Member,
                      pcs: PathConditionStack) extends MemberSymbExLogger(rootLog, member, pcs) {
  /** top level log entries for this member; these log entries were recorded consecutively without branching;
    * in case branching occured, one of these records is a BranchingRecord with all branches as field attached to it */
  var log: Vector[SymbolicRecord] = Vector[SymbolicRecord]()

  override protected def logRecords: Seq[SymbolicRecord] = log

  /** this stack keeps track of BranchingRecords while adding records to the log; as soon as all branches of a
    * BranchingRecord are done, logging has to switch back to the previous BranchingRecord */
  var branchingStack: List[BranchingRecord] = List[BranchingRecord]()

  /** if a record was ignored due to the logConfig, its ID is tracked here and corresponding open and close scope
    * records will be ignored too */
  var ignoredDataRecords: Set[Int] = Set()

  override def toString: String =
    new SimpleTreeRenderer().renderMember(this)

  def appendRecord(r: SymbolicRecord, ignoreBranchingStack: Boolean = false): Unit = {
    if (branchingStack.isEmpty || ignoreBranchingStack) {
      log = log :+ r
    } else {
      branchingStack.head.appendLog(r)
    }
  }

  override def appendDataRecord(r: DataRecord): Unit = {
    val shouldIgnore = logConfig.getRecordConfig(r) match {
      case Some(_) => logConfig.isBlackList
      case None => !logConfig.isBlackList
    }

    if (shouldIgnore) {
      ignoredDataRecords = ignoredDataRecords + r.id
    } else {
      appendRecord(r)
    }
  }

  override def appendScopingRecord(r: ScopingRecord, ignoreBranchingStack: Boolean): Unit = {
    if (!ignoredDataRecords.contains(r.refId)) {
      if (ignoreBranchingStack) {
        log = log :+ r
      } else {
        appendRecord(r)
      }
    }
  }

  override def appendBranchingRecord(r: BranchingRecord): Unit = {
    appendRecord(r)
    branchingStack +:= r
  }

  override def doSwitchToNextBranch(uidBranchPoint: Int): Unit = {
    assert(branchingStack.nonEmpty)
    val branchingRecord = branchingStack.head
    assert(branchingRecord.id == uidBranchPoint)
    // no close scope is inserted because branches are not considered scopes
    branchingRecord.switchToNextBranch()
  }

  override def markBranchReachable(uidBranchPoint: Int): Unit = {
    assert(branchingStack.nonEmpty)
    val branchingRecord = branchingStack.head
    assert(branchingRecord.id == uidBranchPoint)
    branchingRecord.markReachable()
  }

  override def doEndBranchPoint(uidBranchPoint: Int): Unit = {
    assert(branchingStack.nonEmpty)
    val branchingRecord = branchingStack.head
    assert(branchingRecord.id == uidBranchPoint)
    // no close scope is inserted because branches are not considered scopes
    branchingStack = branchingStack.tail
  }
}

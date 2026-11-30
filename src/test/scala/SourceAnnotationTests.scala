// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

package viper.silicon.tests

import java.nio.file.{Path, Paths}
import org.scalatest.Outcome
import org.scalatest.funsuite.AnyFunSuite
import viper.silicon.{Config, Map}
import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.logger.{LogConfig, MemberSymbExLog, SymbExLog, SymbExLogger}
import viper.silicon.logger.records.data.{AfterExecuteRecord, CommentRecord, DataRecord, EndRecord, ExecuteRecord}
import viper.silicon.resources.{FieldID, PredicateID}
import viper.silicon.state.{BasicChunk, BasicChunkIdentifier, Heap, Identifier, State, Store}
import viper.silicon.state.terms.{App, BuiltinEquals, DomainFun, FullPerm, Greater, IntLiteral, Less, NoPerm, Not, Null, PermLess, Plus, Term, Var, sorts}
import viper.silicon.verifier.Verifier
import viper.silver.ast

class SourceAnnotationTests extends AnyFunSuite {
  override protected def withFixture(test: NoArgTest): Outcome = SymbExLogger.synchronized {
    val previousConfig = Verifier.config
    val previousFinder = SymbExLogger.sourceNameFinder
    val previousFilter = SymbExLogger.isRecordLogged
    val previousTarget = SymbExLogger.isPointerTarget
    val previousLoggers = SymbExLogger.loggers.keySet.toSet
    Verifier.config = new Config(Seq())
    SymbExLogger.sourceNameFinder = None
    SymbExLogger.isRecordLogged = None
    SymbExLogger.isPointerTarget = None
    try super.withFixture(test)
    finally {
      SymbExLogger.sourceNameFinder = previousFinder
      SymbExLogger.isRecordLogged = previousFilter
      SymbExLogger.isPointerTarget = previousTarget
      SymbExLogger.loggers.keys.filterNot(previousLoggers.contains).toList.foreach { logger =>
        SymbExLogger.loggers.remove(logger)
      }
      Verifier.config = previousConfig
    }
  }

  private val file = Paths.get("example.gobra")

  private def position(line: Int, column: Int, endLine: Int, endColumn: Int, in: Path = file): ast.Position =
    ast.TranslatedPosition(
      ast.SourcePosition(in, ast.LineColumnPosition(line, column), ast.LineColumnPosition(endLine, endColumn)))

  private val x = ast.LocalVar("x", ast.Int)()
  private val y = ast.LocalVar("y", ast.Ref)()
  /** The value of `y`, which no statement assigns to. Terms can only be created once a test has set the configuration. */
  private lazy val yValue = Var(Identifier("y", "@", "0"), sorts.Ref, false)

  /** The value that the `version`-th assignment gives to `x`. */
  private def xValue(version: Int): Var = Var(Identifier("x", "@", version.toString), sorts.Int, false)

  /** An assignment to `x` that starts at column 2 of `line` and ends on `endLine`. */
  private def assignment(line: Int, endLine: Int = -1, column: Int = 2, in: Path = file): ast.Stmt = {
    val lastLine = if (endLine < 0) line else endLine
    ast.LocalVarAssign(x, ast.IntLit(0)())(pos = position(line, column, lastLine, column + 5, in))
  }

  /** A chunk that is printed as `name(y)`. */
  private def predicate(name: String): BasicChunk =
    BasicChunk(PredicateID, BasicChunkIdentifier(name), Seq(yValue), None,
      Var(Identifier("$t", "@", name), sorts.Snap, false), None, FullPerm, None)

  /** A state in which `x` has the value of its `version`-th assignment and the heap consists of `chunks`. */
  private def state(version: Int, chunks: BasicChunk*): State =
    State(
      g = Store(Seq[(ast.AbstractLocalVar, (Term, Option[ast.Exp]))](x -> (xValue(version), None), y -> (yValue, None))),
      h = Heap(chunks),
      program = ast.Program(Nil, Nil, Nil, Nil, Nil, Nil)(),
      currentMember = None,
      currentBlock = None,
      predicateData = Map.empty,
      functionData = Map.empty)

  /** The record of the state after `statement`, with the given path conditions. */
  private def after(statement: ast.Stmt, state: State, pathConditions: Term*): AfterExecuteRecord =
    new AfterExecuteRecord(statement, state, null) {
      override val pcs: InsertionOrderedSet[Term] = InsertionOrderedSet(pathConditions)
    }

  private class Fixture(lastLine: Int = 4, memberFile: Path = file) {
    private val config = LogConfig.default()
    private val member = ast.Method("test", Nil, Nil, Nil, Nil, None)(pos = position(1, 1, lastLine, 2, memberFile))
    // Records carry their own path conditions: the member's path-condition stack is not inspected.
    val logger = new MemberSymbExLog(SymbExLog(config), config, member, null)
    logger.openMemberScope()

    def log(record: DataRecord): Unit = logger.closeScope(logger.openScope(record))

    /** Logs the state after `statement` as the executor does: the logger first records which chunks of the state
      * hold which values. */
    def executed(statement: ast.Stmt, state: State, pathConditions: Term*): Unit = {
      logger.populateSnaps(state, statement)
      log(after(statement, state, pathConditions: _*))
    }

    /** Logs a branch point with `condition` (None for the edges that leave a block), and in each of its branches
      * what the corresponding element of `branches` logs. */
    def branch(condition: Option[Term])(branches: (() => Unit)*): Unit = {
      val id = logger.insertBranchPoint(branches.size, condition)
      branches.zipWithIndex.foreach { case (records, index) =>
        if (index > 0) logger.switchToNextBranch(id)
        logger.markReachable(id)
        records()
      }
      logger.endBranchPoint(id)
    }

    def annotated(source: String): Seq[String] = {
      logger.closeMemberScope()
      logger.annotateSource(source).split("\n", -1).toSeq
    }
  }

  private val source = "func test() {\n\tx = 1\n\tx = 2\n}"

  test("each line at which a logged statement ends gets the heap and the added path conditions") {
    val f = new Fixture
    val nonNull = Not(BuiltinEquals(yValue, Null))
    f.log(after(assignment(2), state(1, predicate("P")), nonNull, BuiltinEquals(xValue(1), IntLiteral(1))))
    f.log(after(assignment(3), state(2, predicate("P"), predicate("Q")),
      nonNull, BuiltinEquals(xValue(1), IntLiteral(1)), BuiltinEquals(xValue(2), IntLiteral(2))))

    assert(f.annotated(source) == Seq(
      "func test() {",
      // the first logged statement shows all path conditions
      "\tx = 1 // {heap: [P(y)], pcs_added: [(y != null), (x == 1)]}",
      "\tx = 2 // {heap: [P(y), Q(y)], pcs_added: [(x == 2)]}",
      "}"))
  }

  test("only after-execute records are logged") {
    val f = new Fixture
    val first = state(1, predicate("P"))
    f.log(new ExecuteRecord(assignment(2), first, null))
    f.log(new CommentRecord("Precondition", first, null))
    f.log(after(assignment(2), first, BuiltinEquals(xValue(1), IntLiteral(1))))
    f.log(new ExecuteRecord(assignment(3), first, null))
    f.log(new EndRecord(first, null))

    assert(f.annotated(source) == Seq(
      "func test() {", "\tx = 1 // {heap: [P(y)], pcs_added: [(x == 1)]}", "\tx = 2", "}"))
  }

  test("a record that the front end rejects is not logged, and its path conditions count as added later") {
    val f = new Fixture
    val rejected = assignment(2)
    SymbExLogger.isRecordLogged = Some(record => record.value ne rejected)
    f.log(after(rejected, state(1, predicate("P")), BuiltinEquals(xValue(1), IntLiteral(1))))
    f.log(after(assignment(3), state(1), BuiltinEquals(xValue(1), IntLiteral(1)), Less(xValue(1), IntLiteral(5))))

    assert(f.annotated(source) == Seq(
      "func test() {", "\tx = 1", "\tx = 2 // {heap: [], pcs_added: [(x == 1), (x < 5)]}", "}"))
  }

  test("a statement that spans several lines is annotated at its last line") {
    val f = new Fixture
    f.log(after(assignment(2, endLine = 3), state(1, predicate("P")), BuiltinEquals(xValue(1), IntLiteral(1))))
    // an end position at the start of a line: the statement ends on the line before
    f.log(after(ast.Label("returnLabel", Nil)(pos = position(1, 1, 5, 1)), state(1, predicate("Q"))))

    assert(f.annotated(source) == Seq(
      "func test() {", "\tx = 1", "\tx = 2 // {heap: [P(y)], pcs_added: [(x == 1)]}", "} // {heap: [Q(y)], pcs_added: []}"))
  }

  test("consecutive logged statements of a line are shown as one, with all path conditions that they added") {
    val f = new Fixture
    val second = state(2, predicate("P"))
    val secondAssignment = assignment(3)
    // as after the execution of a statement: the value that it assigns to x can be named when x is assigned again
    f.logger.populateSnaps(second, secondAssignment)
    f.log(after(assignment(2), state(1), BuiltinEquals(xValue(1), IntLiteral(1))))
    f.log(after(secondAssignment, second, BuiltinEquals(xValue(1), IntLiteral(1)), BuiltinEquals(xValue(2), IntLiteral(2))))
    f.log(after(assignment(3, column = 9), state(3, predicate("Q")), BuiltinEquals(xValue(1), IntLiteral(1)),
      BuiltinEquals(xValue(2), IntLiteral(2)), BuiltinEquals(xValue(3), Plus(xValue(2), IntLiteral(1)))))

    assert(f.annotated(source)(2) ==
      "\tx = 2 // {heap: [Q(y)], pcs_added: [(x_3_2 == 2), (x == (x_3_2 + 1))]} // x_3_2 = x")
  }

  test("the states of the paths that part at a branch point are guarded by its condition") {
    val f = new Fixture
    val condition = Less(xValue(1), IntLiteral(5))
    f.branch(Some(condition))(
      () => {
        f.log(after(assignment(2), state(1, predicate("P")), condition))
        f.log(after(assignment(3), state(1, predicate("P")), condition))
      },
      () => {
        f.log(after(assignment(2), state(1), Not(condition)))
        // On this path, execution branches once more.
        f.branch(Some(Greater(xValue(1), IntLiteral(9))))(
          () => f.log(after(assignment(3), state(1, predicate("Q")), Not(condition), Greater(xValue(1), IntLiteral(9)))),
          () => f.log(after(assignment(3), state(1), Not(condition), Not(Greater(xValue(1), IntLiteral(9))))))
      })

    assert(f.annotated(source) == Seq(
      "func test() {",
      "\tx = 1 // (x < 5) ? {heap: [P(y)], pcs_added: [(x < 5)]} : {heap: [], pcs_added: [(!(x < 5))]}",
      "\tx = 2 // (x < 5) ? {heap: [P(y)], pcs_added: []} : " +
        "((x > 9) ? {heap: [Q(y)], pcs_added: [(x > 9)]} : {heap: [], pcs_added: [(!(x > 9))]})",
      "}"))
  }

  test("paths with the same state are shown once, and a single path without a condition") {
    val f = new Fixture(lastLine = 5)
    val condition = Less(xValue(1), IntLiteral(5))
    val assigned = BuiltinEquals(xValue(1), IntLiteral(2))
    f.branch(Some(condition))(
      () => {
        f.log(after(assignment(2), state(1, predicate("P")), condition))
        f.log(after(assignment(3), state(1, predicate("P")), condition, assigned))
        f.log(after(assignment(4), state(1), condition, assigned))
      },
      () => {
        f.log(after(assignment(2), state(1, predicate("P")), Not(condition)))
        f.log(after(assignment(3), state(1, predicate("P")), Not(condition), assigned))
        // this path ends before the third assignment
      })

    assert(f.annotated("func test() {\n\tx = 1\n\tx = 2\n\tx = 3\n}") == Seq(
      "func test() {",
      "\tx = 1 // (x < 5) ? {heap: [P(y)], pcs_added: [(x < 5)]} : {heap: [P(y)], pcs_added: [(!(x < 5))]}",
      "\tx = 2 // {heap: [P(y)], pcs_added: [(x == 2)]}",
      "\tx = 3 // {heap: [], pcs_added: []}",
      "}"))
  }

  test("records after a branch point continue after the statement before it") {
    val f = new Fixture(lastLine = 5)
    val condition = Less(xValue(1), IntLiteral(5))
    val before = BuiltinEquals(xValue(1), IntLiteral(1))
    val inBranches = Greater(xValue(1), IntLiteral(0))
    f.log(after(assignment(2), state(1), before))
    f.branch(Some(condition))(
      () => f.log(after(assignment(3), state(1, predicate("P")), before, condition, inBranches)),
      () => f.log(after(assignment(3), state(1, predicate("Q")), before, Not(condition), inBranches)))
    // The branches were joined: what both of them added is new to the path that continues.
    f.log(after(assignment(4), state(1), before, inBranches))

    assert(f.annotated("func test() {\n\tx = 1\n\tx = 2\n\tx = 3\n}").slice(1, 4) == Seq(
      "\tx = 1 // {heap: [], pcs_added: [(x == 1)]}",
      "\tx = 2 // (x < 5) ? {heap: [P(y)], pcs_added: [(x < 5), (x > 0)]} : {heap: [Q(y)], pcs_added: [(!(x < 5)), (x > 0)]}",
      "\tx = 3 // {heap: [], pcs_added: [(x > 0)]}"))
  }

  test("branches that follow the edges of the control flow graph are guarded by the conditions of the edges") {
    val f = new Fixture(lastLine = 5)
    val condition = Less(xValue(1), IntLiteral(5))
    f.log(after(assignment(2), state(1)))
    f.branch(None)(
      // The edge into the then-block: its condition is a branch point whose second branch has no statements.
      () => f.branch(Some(condition))(
        () => {
          f.log(after(assignment(3), state(1, predicate("P")), condition))
          f.log(after(assignment(5), state(1, predicate("P")), condition))
        },
        () => ()),
      // The edge that skips the then-block.
      () => f.branch(Some(Not(condition)))(
        () => f.log(after(assignment(5), state(1), Not(condition))),
        () => ()))

    assert(f.annotated("func test() {\n\tx = 1\n\tif x < 5 { x = 2\n\t}\n\tx = 3\n}") == Seq(
      "func test() {",
      "\tx = 1 // {heap: [], pcs_added: []}",
      "\tif x < 5 { x = 2 // {heap: [P(y)], pcs_added: [(x < 5)]}",
      "\t}",
      "\tx = 3 // (x < 5) ? {heap: [P(y)], pcs_added: []} : {heap: [], pcs_added: [(!(x < 5))]}",
      "}"))
  }

  test("states of a line that are reached one after the other are separated") {
    val f = new Fixture
    // the initialization and the update statement of a loop are on the same line
    f.log(after(assignment(2), state(1), BuiltinEquals(xValue(1), IntLiteral(0))))
    f.log(after(assignment(3), state(2, predicate("P")), BuiltinEquals(xValue(1), IntLiteral(0))))
    f.log(after(assignment(2, column = 20), state(3), BuiltinEquals(xValue(1), IntLiteral(0)),
      BuiltinEquals(xValue(3), IntLiteral(1))))

    assert(f.annotated(source).slice(1, 3) == Seq(
      "\tx = 1 // {heap: [], pcs_added: [(x == 0)]}, then {heap: [], pcs_added: [(x == 1)]}",
      "\tx = 2 // {heap: [P(y)], pcs_added: []}"))
  }

  private def auxiliaryAssigns(f: Fixture, line: Int): scala.collection.mutable.Set[String] =
    f.logger.auxiliaryAssigns.getOrElseUpdate(line, scala.collection.mutable.LinkedHashSet[String]())

  test("the definitions of the names that the states use for earlier values are appended to their lines") {
    val f = new Fixture
    val first = state(1, predicate("P"))
    val firstAssignment = assignment(2)
    // as after the execution of a statement: the logger records the statement that has assigned the value of x
    f.logger.populateSnaps(first, firstAssignment)
    f.log(after(firstAssignment, first, BuiltinEquals(xValue(1), IntLiteral(1))))
    f.log(after(assignment(3), state(2, predicate("P")), BuiltinEquals(xValue(1), IntLiteral(1)),
      BuiltinEquals(xValue(2), Plus(xValue(1), IntLiteral(1)))))
    // the definition of a name that no state uses, as is recorded when a path condition is printed and then left out
    auxiliaryAssigns(f, 3) += "z_3_1 = z"
    // statements that do not define a name, at a line without a logged statement
    auxiliaryAssigns(f, 4) ++= Seq("assert z > 0", "z.f = 1")

    assert(f.annotated(source) == Seq(
      "func test() {",
      "\tx = 1 // {heap: [P(y)], pcs_added: [(x == 1)]} // x_2_2 = x",
      "\tx = 2 // {heap: [P(y)], pcs_added: [(x == (x_2_2 + 1))]}",
      "} // assert z > 0; z.f = 1"))
  }

  test("the definition of a name that only another definition uses is appended as well") {
    val f = new Fixture
    // a predicate instance whose argument is the value of x
    val snapshot = Var(Identifier("$t", "@", "1@01"), sorts.Snap, false)
    val instance = BasicChunk(PredicateID, BasicChunkIdentifier("P"), Seq(xValue(1)), None, snapshot, None, FullPerm, None)
    val first = state(1, instance)
    val firstAssignment = assignment(2)
    f.logger.populateSnaps(first, firstAssignment)
    f.log(after(firstAssignment, first))
    // x is assigned again and the instance is gone: its snapshot gets a name, and so does its argument
    f.log(after(assignment(3), state(2), Not(BuiltinEquals(snapshot, viper.silicon.state.terms.Unit))))

    assert(f.annotated(source) == Seq(
      "func test() {",
      "\tx = 1 // {heap: [P(x)], pcs_added: []} // x_2_2 = x; Pとx_2_2と_2_2 = P(x_2_2)",
      "\tx = 2 // {heap: [], pcs_added: [(Pとx_2_2と_2_2 != UNIT)]}",
      "}"))
  }

  test("the results of a call that no variable holds are defined at the line of the call, if a state uses them") {
    val f = new Fixture
    def named(name: String): ast.Info = ast.SimpleInfo(Seq(name))
    SymbExLogger.sourceNameFinder = Some {
      case node: ast.Infoed => node.info.comment.headOption
      case _ => None
    }
    def result(name: String): Var = Var(Identifier(name, "@", "5@01"), sorts.Int, false)
    def call(line: Int, name: String, results: Int): ast.MethodCall =
      ast.MethodCall(name + "_F", Nil, (0 until results).map(index => ast.LocalVar(s"N$index", ast.Int)()))(
        position(line, 6, line, 9), named(name), ast.NoTrafos)
    // `x = f() + 1`, and `x = 2` after a call `g()` with three results, of which a path condition is about the second
    val (single, second, third) = (result("res"), result("b"), result("c"))
    // as the executor does at a call: the result parameters of the callees, which have these names in the source
    Seq("res", "b", "c").foreach(name => f.logger.registerVariable(ast.LocalVarDecl(name, ast.Int)(info = named(name))))
    f.logger.registerCallResult(single, call(2, "f", 1), Nil, 0)
    val threeResults = call(3, "g", 3)
    f.logger.registerCallResult(second, threeResults, Nil, 1)
    f.logger.registerCallResult(third, threeResults, Nil, 2)
    f.log(after(assignment(2), state(1), BuiltinEquals(xValue(1), Plus(single, IntLiteral(1)))))
    f.log(after(assignment(3), state(2), BuiltinEquals(xValue(1), Plus(single, IntLiteral(1))),
      Less(IntLiteral(0), second)))
    // the third result is only printed here, not in a state: its definition is not appended
    f.logger.formatTerm(third, state(2), InsertionOrderedSet.empty[Term])

    assert(f.annotated(source) == Seq(
      "func test() {",
      "\tx = 1 // {heap: [], pcs_added: [(x == (fとと_2_6 + 1))]} // fとと_2_6 = f()",
      "\tx = 2 // {heap: [], pcs_added: [(0 < gとととb_3_6)]} // _, gとととb_3_6, _ = g()",
      "}"))
  }

  test("statements of other files are not logged, and their path conditions count as added later") {
    val f = new Fixture
    f.log(after(assignment(2, in = Paths.get("other.gobra")), state(1, predicate("P")), BuiltinEquals(xValue(1), IntLiteral(1))))
    f.log(after(assignment(3), state(1), BuiltinEquals(xValue(1), IntLiteral(1))))
    // a statement without a position
    f.log(after(ast.LocalVarAssign(x, ast.IntLit(0)())(), state(1, predicate("Q"))))

    assert(f.annotated(source) == Seq(
      "func test() {", "\tx = 1", "\tx = 2 // {heap: [], pcs_added: [(x == 1)]}", "}"))
  }

  test("only comments are added: line ends are kept, and a second log annotates the result of the first") {
    val first = new Fixture
    first.log(after(assignment(2), state(1, predicate("P"))))
    val second = new Fixture
    second.log(after(assignment(2), state(1, predicate("Q"))))
    second.log(after(assignment(9), state(1))) // not a line of the source
    val windows = "func test() {\r\n\tx = 1\r\n}\r\n"

    assert(first.logger.annotateSource(windows) == "func test() {\r\n\tx = 1 // {heap: [P(y)], pcs_added: []}\r\n}\r\n")
    assert(second.logger.annotateSource(first.logger.annotateSource(windows)) ==
      "func test() {\r\n\tx = 1 // {heap: [P(y)], pcs_added: []} // {heap: [Q(y)], pcs_added: []}\r\n}\r\n")
    assert(new Fixture().logger.annotateSource(windows) == windows)

    // a comment stays on its line, and does not end a block comment that the line is a part of
    val broken = new Fixture
    auxiliaryAssigns(broken, 2) += "fold P(b)\n  */ c"
    assert(broken.annotated("/*@\nassert true\n@*/") == Seq("/*@", "assert true // fold P(b) * / c", "@*/"))
  }

  test("a state that cannot be printed does not stop the annotation of other lines") {
    val f = new Fixture
    // the value of a field that the logger has not seen in any heap
    val unknown = Var(Identifier("$t", "@", "9"), sorts.Ref, false)
    val chunk = BasicChunk(PredicateID, BasicChunkIdentifier("P"), Seq(unknown), None,
      Var(Identifier("$t", "@", "P"), sorts.Snap, false), None, FullPerm, None)
    f.log(after(assignment(2), state(1, chunk), BuiltinEquals(xValue(1), IntLiteral(1))))
    f.log(after(assignment(3), state(1, predicate("Q")), BuiltinEquals(xValue(1), IntLiteral(1))))

    val lines = f.annotated(source)
    assert(lines(1).startsWith("\tx = 1 // {heap: <not printable: "))
    assert(lines(1).endsWith(">, pcs_added: [(x == 1)]}"))
    assert(lines(2) == "\tx = 2 // {heap: [Q(y)], pcs_added: []}")
  }

  test("path conditions that compare a text with itself are left out") {
    val f = new Fixture
    val copy = ast.LocalVar("x_copy", ast.Int)()
    val copyValue = Var(Identifier("x_copy", "@", "0"), sorts.Int, false)
    // two variables with the same source name, which the logger does not know as a parameter and its copy
    SymbExLogger.sourceNameFinder = Some {
      case local: ast.AbstractLocalVar if local.name == "x_copy" => Some("x")
      case _ => None
    }
    f.logger.registerVariable(copy)
    val current = state(1)
    val withCopy = current.copy(g = current.g + (copy -> (copyValue, None)))
    f.log(after(assignment(2), withCopy, BuiltinEquals(copyValue, xValue(1)),
      BuiltinEquals(Plus(copyValue, IntLiteral(1)), Plus(xValue(1), IntLiteral(2)))))

    assert(f.annotated(source)(1) == "\tx = 1 // {heap: [], pcs_added: [((x + 1) == (x + 2))]}")
  }

  /** A read permission that Silicon has chosen: the formatter marks it as not printable (`🐉$k@4@16🐉`). */
  private lazy val readPermission = Var(Identifier("$k", "@", "4@16"), sorts.Perm, false)

  test("path conditions that are not printed as source code are left out") {
    val f = new Fixture
    // the length of a slice in Gobra's encoding, which is printed by the name of Silicon's symbol: slen[Int](y)
    val sliceLength = App(DomainFun(Identifier("slen[Int]"), Seq(sorts.Ref), sorts.Int), Seq(yValue))
    f.log(after(assignment(2), state(1, predicate("P")),
      PermLess(NoPerm, readPermission),      // a term that is marked as not printable
      Less(xValue(1), sliceLength),          // an encoded name
      Greater(xValue(0), IntLiteral(0)),     // old(x): an earlier value of x that has no name
      BuiltinEquals(xValue(1), IntLiteral(1))))

    assert(f.annotated(source)(1) == "\tx = 1 // {heap: [P(y)], pcs_added: [(x == 1)]}")
  }

  test("a path condition with a name that stands for text that is not source code is left out") {
    val f = new Fixture
    // a heap location that is not a field of a struct, e.g. the target of a pointer to an integer when no front end
    // reports which fields hold such targets: it is printed by its encoding, and so is the definition of the name
    // that an earlier value of it gets
    val pointer = Var(Identifier("p", "@", "1@01"), sorts.Ref, false)
    def target(value: Term): BasicChunk =
      BasicChunk(FieldID, BasicChunkIdentifier("Intint$$$$_E_$$$"), Seq(pointer), None, value, None, FullPerm, None)
    val firstValue = Var(Identifier("$t", "@", "2@01"), sorts.Int, false)
    val secondValue = Var(Identifier("$t", "@", "3@01"), sorts.Int, false)
    val first = state(1, target(firstValue))
    val second = state(1, target(secondValue))
    val assigned = BuiltinEquals(xValue(1), IntLiteral(1))
    f.logger.populateSnaps(first, assignment(2))
    f.log(after(assignment(2), first, assigned))
    f.logger.populateSnaps(second, assignment(3))
    f.log(after(assignment(3), second, assigned,
      BuiltinEquals(secondValue, Plus(firstValue, IntLiteral(1))), // the location itself is not source code
      Less(xValue(1), firstValue),                                 // only the name of its earlier value is not
      Less(xValue(1), IntLiteral(5))))

    assert(f.annotated(source) == Seq(
      "func test() {",
      // The heap is shown completely. The definition とpと1と01ととIntintとととと_E_ととと_2_2 = {p@1@01}#Intint$$$$_E_$$$
      // is not appended to this line: no comment uses the name any more.
      "\tx = 1 // {heap: [acc({p@1@01}#Intint$$$$_E_$$$)], pcs_added: [(x == 1)]}",
      "\tx = 2 // {heap: [acc({p@1@01}#Intint$$$$_E_$$$)], pcs_added: [(x < 5)]}",
      "}"))
  }

  test("path conditions about the target of a pointer are shown if the front end reports the field that holds it") {
    val field = ast.Field("Intint$$$$_E_$$$", ast.Int)()
    SymbExLogger.isPointerTarget = Some(_ == field)
    val f = new Fixture
    // as in the test before, with the pointer y
    def target(value: Term): BasicChunk =
      BasicChunk(FieldID, BasicChunkIdentifier(field.name), Seq(yValue), None, value, None, FullPerm, None)
    def declaring(state: State): State = state.copy(program = ast.Program(Nil, Seq(field), Nil, Nil, Nil, Nil)())
    val firstValue = Var(Identifier("$t", "@", "2@01"), sorts.Int, false)
    val secondValue = Var(Identifier("$t", "@", "3@01"), sorts.Int, false)
    val assigned = BuiltinEquals(xValue(1), IntLiteral(1))
    f.executed(assignment(2), declaring(state(1, target(firstValue))), assigned)
    f.executed(assignment(3), declaring(state(1, target(secondValue))), assigned,
      BuiltinEquals(secondValue, Plus(firstValue, IntLiteral(1))),
      Less(xValue(1), firstValue))

    assert(f.annotated(source) == Seq(
      "func test() {",
      // The permission to the target is written with the pointer, and its value as the dereference. The earlier
      // value of the target has a name, which is defined at the line of the statement after which the target first
      // held it.
      "\tx = 1 // {heap: [acc(y)], pcs_added: [(x == 1)]} // とy_2_2 = *y",
      "\tx = 2 // {heap: [acc(y)], pcs_added: [(*y == (とy_2_2 + 1)), (x < とy_2_2)]}",
      "}"))
  }

  test("the condition of a branch point is shown as it is printed, and paths that only differ in what is left out are shown as one") {
    val f = new Fixture
    val condition = PermLess(NoPerm, readPermission)
    f.branch(Some(condition))(
      () => {
        f.log(after(assignment(2), state(1), condition))
        f.log(after(assignment(3), state(1, predicate("P")), condition))
      },
      () => {
        f.log(after(assignment(2), state(1), Not(condition)))
        f.log(after(assignment(3), state(1, predicate("Q")), Not(condition)))
      })

    assert(f.annotated(source).slice(1, 3) == Seq(
      // after the first statement, the paths only differ in the condition, which is left out as a path condition
      "\tx = 1 // {heap: [], pcs_added: []}",
      "\tx = 2 // (0.0<🐉$k@4@16🐉) ? {heap: [P(y)], pcs_added: []} : {heap: [Q(y)], pcs_added: []}"))
  }

  /** A chunk that is printed as `name(argument)` and holds `value`. */
  private def holding(name: String, argument: Term, value: Term): BasicChunk =
    BasicChunk(PredicateID, BasicChunkIdentifier(name), Seq(argument), None, value, None, FullPerm, None)

  /** A value that chunks hold, i.e. a snapshot, and a path condition about it, which is printed by its name. */
  private lazy val heldValue = Var(Identifier("$t", "@", "1@01"), sorts.Snap, false)
  private lazy val isHeld = Not(BuiltinEquals(heldValue, viper.silicon.state.terms.Unit))

  /** The condition of the branch points of the following tests. */
  private lazy val yIsNull = BuiltinEquals(yValue, Null)

  test("a value is named after the chunk that holds it in the state that is shown") {
    val f = new Fixture
    // Two paths refer to one predicate instance through different values of x, as after `x := *p; unfold list(x)`
    // in each branch of an if statement. The instance holds the same value on both paths.
    f.branch(Some(yIsNull))(
      () => f.executed(assignment(2), state(1, holding("P", xValue(1), heldValue)), yIsNull, isHeld),
      () => f.executed(assignment(2), state(2, holding("P", xValue(2), heldValue)), Not(yIsNull), isHeld))

    // On the second path, the value is not named after the chunk of the first path, P(x_2_2).
    assert(f.annotated(source)(1) ==
      "\tx = 1 // (y == null) ? {heap: [P(x)], pcs_added: [(y == null), (P(x) != UNIT)]} : " +
        "{heap: [P(x)], pcs_added: [(y != null), (P(x) != UNIT)]}")
  }

  test("a value that no chunk holds any more is named after the chunk that first held it on the same path") {
    val f = new Fixture
    f.branch(Some(yIsNull))(
      () => {
        f.executed(assignment(2), state(1, holding("P", xValue(1), heldValue)), yIsNull)
        f.executed(assignment(3), state(2), yIsNull, isHeld)
      },
      () => {
        f.executed(assignment(2), state(1, holding("Q", yValue, heldValue)), Not(yIsNull))
        f.executed(assignment(3), state(2), Not(yIsNull), isHeld)
      })

    assert(f.annotated(source).slice(1, 3) == Seq(
      "\tx = 1 // (y == null) ? {heap: [P(x)], pcs_added: [(y == null)]} : {heap: [Q(y)], pcs_added: [(y != null)]}" +
        " // x_2_2 = x; Pとx_2_2と_2_2 = P(x_2_2); Qとyと_2_2 = Q(y)",
      "\tx = 2 // (y == null) ? {heap: [], pcs_added: [(Pとx_2_2と_2_2 != UNIT)]} : " +
        "{heap: [], pcs_added: [(Qとyと_2_2 != UNIT)]}"))
  }

  test("a value is named after a chunk that holds it later on its path, but not after a chunk of another path") {
    val f = new Fixture
    val otherValue = Var(Identifier("$t", "@", "2@01"), sorts.Snap, false)
    val otherIsHeld = Not(BuiltinEquals(otherValue, viper.silicon.state.terms.Unit))
    // A path condition can mention a value before a chunk holds it, e.g. the value of a field in a predicate
    // instance that a later statement unfolds.
    f.executed(assignment(2), state(1), isHeld)
    f.branch(Some(yIsNull))(
      () => f.executed(assignment(3), state(1, holding("P", yValue, heldValue), holding("Q", yValue, otherValue)),
        isHeld, yIsNull),
      // On this path, no chunk ever holds the other value: the path condition about it is not shown.
      () => f.executed(assignment(3), state(1), isHeld, Not(yIsNull), otherIsHeld))

    assert(f.annotated(source).slice(1, 3) == Seq(
      "\tx = 1 // {heap: [], pcs_added: [(Pとyと_3_2 != UNIT)]}",
      "\tx = 2 // (y == null) ? {heap: [P(y), Q(y)], pcs_added: [(y == null)]} : {heap: [], pcs_added: [(y != null)]}" +
        " // Pとyと_3_2 = P(y)"))
  }
}

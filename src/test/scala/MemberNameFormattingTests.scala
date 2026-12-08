// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

package viper.silicon.tests

import java.nio.file.Paths
import org.scalatest.Outcome
import org.scalatest.funsuite.AnyFunSuite
import viper.silicon.{Config, Map}
import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.logger.{LogConfig, MemberSymbExLog, SymbExLog, SymbExLogger}
import viper.silicon.resources.PredicateID
import viper.silicon.state.{BasicChunk, BasicChunkIdentifier, Identifier, State, Store}
import viper.silicon.state.terms.{App, BuiltinEquals, DomainFun, FractionPermLiteral, FullPerm, HeapDepFun, IntLiteral, Not, Term, Unit => SnapshotUnit, Var, sorts}
import viper.silicon.verifier.Verifier
import viper.silver.ast
import viper.silver.utility.Common.Rational

class MemberNameFormattingTests extends AnyFunSuite {
  override protected def withFixture(test: NoArgTest): Outcome = SymbExLogger.synchronized {
    val previousConfig = Verifier.config
    val previousFinder = SymbExLogger.sourceNameFinder
    val previousMemberFinder = SymbExLogger.sourceNameInMember
    val previousReceivers = SymbExLogger.hasReceiver
    val previousLoggers = SymbExLogger.loggers.keySet.toSet
    Verifier.config = new Config(Seq())
    SymbExLogger.sourceNameFinder = Some {
      case node: ast.Infoed => node.info.comment.headOption
      case _ => None
    }
    // a member whose source information says so has a receiver in the source (`receiverInfo`)
    SymbExLogger.hasReceiver = Some {
      case node: ast.Infoed => node.info.comment.contains(receiverMark)
      case _ => false
    }
    try super.withFixture(test)
    finally {
      SymbExLogger.sourceNameFinder = previousFinder
      SymbExLogger.sourceNameInMember = previousMemberFinder
      SymbExLogger.hasReceiver = previousReceivers
      SymbExLogger.loggers.keys.filterNot(previousLoggers.contains).toList.foreach { logger =>
        SymbExLogger.loggers.remove(logger)
      }
      Verifier.config = previousConfig
    }
  }

  private def info(sourceName: Option[String]): ast.Info =
    sourceName.fold[ast.Info](ast.NoInfo)(name => ast.SimpleInfo(Seq(name)))

  private def newLogger(member: ast.Method = ast.Method("test", Nil, Nil, Nil, Nil, None)()): MemberSymbExLog = {
    val config = LogConfig.default()
    // Formatting does not inspect the member's path-condition stack.
    new MemberSymbExLog(SymbExLog(config), config, member, null)
  }

  // The states built here come without path conditions.
  private val noPcs = InsertionOrderedSet.empty[Term]

  private def state(functions: Seq[ast.Function] = Nil, predicates: Seq[ast.Predicate] = Nil): State =
    State(
      g = Store(),
      program = ast.Program(Nil, Nil, functions, predicates, Nil, Nil)(),
      currentMember = None,
      currentBlock = None,
      predicateData = Map.empty,
      functionData = Map.empty)

  private def function(encodedName: String, sourceName: Option[String]): ast.Function =
    ast.Function(encodedName, Seq(ast.LocalVarDecl("left", ast.Int)(), ast.LocalVarDecl("right", ast.Int)()),
      ast.Int, Nil, Nil, None)(info = info(sourceName))

  private def application(encodedName: String,
                          sourceName: Option[String],
                          position: ast.Position = ast.NoPosition): ast.FuncApp =
    ast.FuncApp(encodedName, Seq(ast.IntLit(7)(), ast.IntLit(9)()))(
      position, info(sourceName), ast.Int, ast.NoTrafos)

  private def functionTerm(encodedName: String): Term =
    App(HeapDepFun(Identifier(encodedName), Seq(sorts.Snap, sorts.Int, sorts.Int), sorts.Int),
      Seq(SnapshotUnit, IntLiteral(7), IntLiteral(9)))

  private def predicate(encodedName: String, sourceName: Option[String]): ast.Predicate =
    ast.Predicate(encodedName, Seq(ast.LocalVarDecl("arg", ast.Int)()), None)(info = info(sourceName))

  private def access(encodedName: String, sourceName: Option[String], argument: Int = 1): ast.PredicateAccess =
    ast.PredicateAccess(Seq(ast.IntLit(argument)()), encodedName)(info = info(sourceName))

  private def chunk(encodedName: String, argument: Int = 1): BasicChunk =
    BasicChunk(PredicateID, BasicChunkIdentifier(encodedName), Seq(IntLiteral(argument)), None,
      SnapshotUnit, None, FullPerm, None)

  test("pure function applications use original source names with opaque symbolic identifiers") {
    val logger = newLogger()
    val encodedName = "source_name_42_F_deadbeef_F"
    val term = functionTerm(encodedName + "%opaque")
    val position = ast.TranslatedPosition(ast.SourcePosition(Paths.get("members.gobra"), 12, 8))
    logger.functionApps.update(term, application(encodedName, Some("source_name_42_F"), position))

    assert(logger.formatTerm(term, state(), noPcs) == "source_name_42_F(7, 9)")
  }

  test("pure function call metadata takes precedence over declaration metadata") {
    val logger = newLogger()
    val encodedName = "apply_deadbeef_F"
    val term = functionTerm(encodedName)
    logger.functionApps.update(term, application(encodedName, Some("atCall")))

    assert(logger.formatTerm(term, state(functions = Seq(function(encodedName, Some("atDeclaration")))), noPcs) ==
      "atCall(7, 9)")
  }

  test("pure functions without recorded applications use declaration metadata") {
    val logger = newLogger()
    val encodedName = "size_deadbeef_PMTree"

    assert(logger.formatTerm(functionTerm(encodedName), state(functions = Seq(function(encodedName, Some("size")))), noPcs) ==
      "size(7, 9)")
  }

  test("opaque pure function terms locate declarations through the recorded original application") {
    val logger = newLogger()
    val encodedName = "size_deadbeef_F"
    val term = functionTerm(encodedName + "%opaque")
    logger.functionApps.update(term, application(encodedName, None))

    assert(logger.formatTerm(term, state(functions = Seq(function(encodedName, Some("size")))), noPcs) ==
      "size(7, 9)")
  }

  test("pure function terms without an application or declaration preserve their encoded identifiers") {
    val logger = newLogger()
    val encodedName = "generated_function_42"

    assert(logger.formatTerm(functionTerm(encodedName), state(), noPcs) == "generated_function_42(7, 9)")
  }

  test("pure function fallback omits recorded source positions without source-name metadata") {
    val logger = newLogger()
    val encodedName = "read_deadbeef_F"
    val term = functionTerm(encodedName)
    val position = ast.TranslatedPosition(ast.SourcePosition(Paths.get("members.gobra"), 4, 3))
    logger.functionApps.update(term, application(encodedName, None, position))

    assert(logger.formatTerm(term, state(functions = Seq(function(encodedName, None))), noPcs) ==
      "read_deadbeef_F(7, 9)")
  }

  test("pure functions preserve encoded identifiers when the source-name callback is absent") {
    SymbExLogger.sourceNameFinder = None
    val logger = newLogger()
    val encodedName = "read_deadbeef_F"
    val term = functionTerm(encodedName)
    logger.functionApps.update(term, application(encodedName, Some("read")))

    assert(logger.formatTerm(term, state(functions = Seq(function(encodedName, Some("read")))), noPcs) ==
      "read_deadbeef_F(7, 9)")
  }

  // Gobra's encoding of `nil` of type `*T` for a struct type T: the default value of the shared struct `T@`.
  private val sharedStructDefaultName = "shStructDefault_$val_Int_a_next_ShStruct2[Int,Ref]_a$"

  private def sharedStructDefaultTerm(identifier: Identifier): Term =
    App(HeapDepFun(identifier, Seq(sorts.Snap), sorts.Ref), Seq(SnapshotUnit))

  test("the default value of a shared struct is printed as nil") {
    val logger = newLogger()
    val term = sharedStructDefaultTerm(Identifier(sharedStructDefaultName))
    logger.functionApps.update(term,
      ast.FuncApp(sharedStructDefaultName, Nil)(ast.NoPosition, ast.NoInfo, ast.Ref, ast.NoTrafos))

    assert(logger.formatTerm(term, state(), noPcs) == "nil")
  }

  test("the default value of a shared struct is printed as nil without a recorded application") {
    val logger = newLogger()
    val pointer = Var(Identifier("p_V0"), sorts.Ref, false)
    val term = sharedStructDefaultTerm(Identifier(sharedStructDefaultName))
    val limited = sharedStructDefaultTerm(Identifier(sharedStructDefaultName).withSuffix("%", "limited"))

    assert(logger.formatTerm(term, state(), noPcs) == "nil")
    assert(logger.formatTerm(limited, state(), noPcs) == "nil")
    assert(logger.formatTerm(Not(BuiltinEquals(pointer, term)), state(), noPcs) == "(p_V0 != nil)")
  }

  test("functions whose names merely contain the shared struct default keep their names") {
    val logger = newLogger()
    val encodedName = "my_shStructDefault_F"

    assert(logger.formatTerm(functionTerm(encodedName), state(), noPcs) == "my_shStructDefault_F(7, 9)")
  }

  test("ordinary predicate chunks use source names from their declarations") {
    val logger = newLogger()
    val encodedName = "valid_state_42_deadbeef_PMTree"
    val current = state(predicates = Seq(predicate(encodedName, Some("valid_state_42"))))

    assert(logger.formatBasicChunk(chunk(encodedName), current, noPcs) == "valid_state_42(1) == UNIT")
  }

  test("predicate access metadata takes precedence over declaration metadata") {
    val logger = newLogger()
    val encodedName = "valid_deadbeef_F"
    logger.registerPredicateAccess(access(encodedName, Some("atCall")), Seq(IntLiteral(1)))
    val current = state(predicates = Seq(predicate(encodedName, Some("atDeclaration"))))

    assert(logger.formatBasicChunk(chunk(encodedName), current, noPcs) == "atCall(1) == UNIT")
  }

  test("dynamic predicate names are associated with their evaluated arguments") {
    val logger = newLogger()
    val encodedName = "dynamic_pred_0"
    // The same source argument can evaluate to different terms in different states.
    logger.registerPredicateAccess(access(encodedName, Some("first")), Seq(IntLiteral(1)))
    logger.registerPredicateAccess(access(encodedName, Some("second")), Seq(IntLiteral(2)))

    assert(logger.formatBasicChunk(chunk(encodedName, 1), state(), noPcs) == "first(1) == UNIT")
    assert(logger.formatBasicChunk(chunk(encodedName, 2), state(), noPcs) == "second(2) == UNIT")
    assert(logger.formatBasicChunk(chunk(encodedName, 3), state(), noPcs) == "dynamic_pred_0(3) == UNIT")
  }

  test("repeated predicate registrations with the same source name remain unambiguous") {
    val logger = newLogger()
    val encodedName = "dynamic_pred_0"
    logger.registerPredicateAccess(access(encodedName, Some("valid")), Seq(IntLiteral(1)))
    logger.registerPredicateAccess(access(encodedName, Some("valid")), Seq(IntLiteral(1)))

    assert(logger.formatBasicChunk(chunk(encodedName), state(), noPcs) == "valid(1) == UNIT")
  }

  test("ambiguous dynamic predicate accesses retain the encoded name for those arguments") {
    val logger = newLogger()
    val encodedName = "dynamic_pred_0"
    logger.registerPredicateAccess(access(encodedName, Some("first")), Seq(IntLiteral(1)))
    logger.registerPredicateAccess(access(encodedName, Some("second")), Seq(IntLiteral(1)))
    logger.registerPredicateAccess(access(encodedName, Some("first")), Seq(IntLiteral(1)))
    logger.registerPredicateAccess(access(encodedName, Some("third")), Seq(IntLiteral(2)))

    assert(logger.formatBasicChunk(chunk(encodedName, 1), state(), noPcs) == "dynamic_pred_0(1) == UNIT")
    assert(logger.formatBasicChunk(chunk(encodedName, 2), state(), noPcs) == "third(2) == UNIT")
  }

  test("predicate chunks without source metadata preserve their encoded names") {
    val logger = newLogger()
    val encodedName = "generated_predicate_42"
    logger.registerPredicateAccess(access(encodedName, None), Seq(IntLiteral(1)))

    assert(logger.formatBasicChunk(chunk(encodedName), state(), noPcs) == "generated_predicate_42(1) == UNIT")
    assert(logger.formatBasicChunk(chunk(encodedName), state(predicates = Seq(predicate(encodedName, None))), noPcs) ==
      "generated_predicate_42(1) == UNIT")
  }

  test("predicate chunks preserve encoded names when the source-name callback is absent") {
    SymbExLogger.sourceNameFinder = None
    val logger = newLogger()
    val encodedName = "valid_deadbeef_F"
    logger.registerPredicateAccess(access(encodedName, Some("valid")), Seq(IntLiteral(1)))

    assert(logger.formatBasicChunk(chunk(encodedName), state(predicates = Seq(predicate(encodedName, Some("valid")))), noPcs) ==
      "valid_deadbeef_F(1) == UNIT")
  }

  test("predicate access names are isolated per member and cleared by reset") {
    val first = newLogger()
    val second = newLogger()
    val encodedName = "dynamic_pred_0"
    first.registerPredicateAccess(access(encodedName, Some("first")), Seq(IntLiteral(1)))
    assert(second.formatBasicChunk(chunk(encodedName), state(), noPcs) == "dynamic_pred_0(1) == UNIT")
    second.registerPredicateAccess(access(encodedName, Some("second")), Seq(IntLiteral(1)))

    assert(first.formatBasicChunk(chunk(encodedName), state(), noPcs) == "first(1) == UNIT")
    assert(second.formatBasicChunk(chunk(encodedName), state(), noPcs) == "second(1) == UNIT")
    first.resetMaps()
    assert(first.formatBasicChunk(chunk(encodedName), state(), noPcs) == "dynamic_pred_0(1) == UNIT")
    assert(second.formatBasicChunk(chunk(encodedName), state(), noPcs) == "second(1) == UNIT")
    first.registerPredicateAccess(access(encodedName, Some("afterReset")), Seq(IntLiteral(1)))
    assert(first.formatBasicChunk(chunk(encodedName), state(), noPcs) == "afterReset(1) == UNIT")
  }

  private val receiverMark = "has a receiver"

  /** The source information of a predicate or function that has a receiver in the source. */
  private def receiverInfo(sourceName: String): ast.Info = ast.SimpleInfo(Seq(sourceName, receiverMark))

  private val self = ast.LocalVar("self", ast.Ref)()
  /** The value of `self`. Terms can only be created once a test has set the configuration. */
  private lazy val selfValue = Var(Identifier("self", "@", "0"), sorts.Ref, false)

  /** A state in which `self` is a variable, with a program that declares `predicates` and `functions`. */
  private def stateWithSelf(functions: Seq[ast.Function] = Nil, predicates: Seq[ast.Predicate] = Nil): State =
    state(functions, predicates).copy(
      g = Store(Seq[(ast.AbstractLocalVar, (Term, Option[ast.Exp]))](self -> (selfValue, None))))

  /** A predicate of which the first parameter is the receiver, if it has `information` that says so. */
  private def memberPredicate(encodedName: String, information: ast.Info): ast.Predicate =
    ast.Predicate(encodedName, Seq(ast.LocalVarDecl("self", ast.Ref)(), ast.LocalVarDecl("arg", ast.Int)()), None)(
      info = information)

  /** An instance of a predicate, which holds a value that is not printed. */
  private def instance(encodedName: String, arguments: Term*): BasicChunk =
    BasicChunk(PredicateID, BasicChunkIdentifier(encodedName), arguments, None,
      Var(Identifier("$t", "@", "1"), sorts.Snap, false), None, FullPerm, None)

  test("a predicate with a receiver is applied to it as in the source") {
    val logger = newLogger()
    val encodedName = "Mem_deadbeef_PMCell"
    val current = stateWithSelf(predicates = Seq(memberPredicate(encodedName, receiverInfo("Mem"))))
    val alone = instance(encodedName, selfValue)
    val withArguments = instance(encodedName, selfValue, IntLiteral(1), IntLiteral(2))

    assert(logger.formatBasicChunk(alone, current, noPcs) == "self.Mem()")
    assert(logger.formatBasicChunk(withArguments, current, noPcs) == "self.Mem(1, 2)")
    // as a permission, with an amount
    val half = alone.withPerm(FractionPermLiteral(Rational(1, 2)), None)
    assert(logger.formatChunks(Seq(alone, half), current, noPcs) == Seq("self.Mem()", "acc(self.Mem(), 1/2)"))
    // a predicate without a receiver is applied to all its arguments
    val function = "valid_deadbeef_F"
    assert(logger.formatBasicChunk(instance(function, selfValue, IntLiteral(1)),
      stateWithSelf(predicates = Seq(memberPredicate(function, info(Some("valid"))))), noPcs) == "valid(self, 1)")
  }

  test("the access of a predicate instance says whether it has a receiver, before the declaration") {
    val logger = newLogger()
    // a predicate of the encoding that stands for several predicates of the source
    val encodedName = "dynamic_pred_0"
    def accessOf(argument: Int, information: ast.Info): ast.PredicateAccess =
      ast.PredicateAccess(Seq(self, ast.IntLit(argument)()), encodedName)(info = information)
    logger.registerPredicateAccess(accessOf(1, receiverInfo("Mem")), Seq(selfValue, IntLiteral(1)))
    logger.registerPredicateAccess(accessOf(2, info(Some("cellMem"))), Seq(selfValue, IntLiteral(2)))
    // one name, with and without a receiver: the accesses do not agree
    logger.registerPredicateAccess(accessOf(3, receiverInfo("Mem")), Seq(selfValue, IntLiteral(3)))
    logger.registerPredicateAccess(accessOf(3, info(Some("Mem"))), Seq(selfValue, IntLiteral(3)))
    val current = stateWithSelf(predicates = Seq(memberPredicate(encodedName, ast.NoInfo)))

    assert(logger.formatBasicChunk(instance(encodedName, selfValue, IntLiteral(1)), current, noPcs) == "self.Mem(1)")
    assert(logger.formatBasicChunk(instance(encodedName, selfValue, IntLiteral(2)), current, noPcs) == "cellMem(self, 2)")
    assert(logger.formatBasicChunk(instance(encodedName, selfValue, IntLiteral(3)), current, noPcs) ==
      "dynamic_pred_0(self, 3)")
  }

  /** An application of a function to `self` and 7, after the snapshot of its precondition. */
  private def memberTerm(encodedName: String): Term =
    App(HeapDepFun(Identifier(encodedName), Seq(sorts.Snap, sorts.Ref, sorts.Int), sorts.Int),
      Seq(SnapshotUnit, selfValue, IntLiteral(7)))

  private def memberFunction(encodedName: String, information: ast.Info): ast.Function =
    ast.Function(encodedName, Seq(ast.LocalVarDecl("self", ast.Ref)(), ast.LocalVarDecl("index", ast.Int)()),
      ast.Int, Nil, Nil, None)(info = information)

  test("a function with a receiver is applied to it as in the source") {
    val logger = newLogger()
    val encodedName = "Get_deadbeef_PMCell"
    val term = memberTerm(encodedName)
    val declared = stateWithSelf(functions = Seq(memberFunction(encodedName, receiverInfo("Get"))))

    assert(logger.formatTerm(term, declared, noPcs) == "self.Get(7)")
    assert(logger.formatTerm(BuiltinEquals(term, IntLiteral(0)), declared, noPcs) == "(self.Get(7) == 0)")
    // the recorded application decides, before the declaration
    logger.functionApps.update(term,
      ast.FuncApp(encodedName, Seq(self, ast.IntLit(7)()))(ast.NoPosition, info(Some("get")), ast.Int, ast.NoTrafos))
    assert(logger.formatTerm(term, declared, noPcs) == "get(self, 7)")
    // a function without arguments other than the receiver
    val alone = App(HeapDepFun(Identifier("Size_deadbeef_PMCell"), Seq(sorts.Snap, sorts.Ref), sorts.Int),
      Seq(SnapshotUnit, selfValue))
    logger.functionApps.update(alone,
      ast.FuncApp("Size_deadbeef_PMCell", Seq(self))(ast.NoPosition, receiverInfo("Size"), ast.Int, ast.NoTrafos))
    assert(logger.formatTerm(alone, stateWithSelf(), noPcs) == "self.Size()")
  }

  test("a member is selected from its receiver as a selector binds") {
    val logger = newLogger()
    val encodedName = "Mem_deadbeef_PMCell"
    val current = stateWithSelf(predicates = Seq(memberPredicate(encodedName, receiverInfo("Mem"))))
    // the address of a field of a struct, i.e. a pointer to the field: the member is selected from the field
    val fieldAddress = App(DomainFun(Identifier("ShStructget1of2"), Seq(sorts.Ref), sorts.Ref), Seq(selfValue))
    assert(logger.formatTerm(fieldAddress, current, noPcs) == "&self.#1")
    assert(logger.formatBasicChunk(instance(encodedName, fieldAddress), current, noPcs) == "self.#1.Mem()")
    // a selector binds tighter than a unary operator
    assert(logger.formatBasicChunk(instance(encodedName, IntLiteral(-1)), current, noPcs) == "(-1).Mem()")
  }

  test("a receiver that an interface value holds is printed as the value") {
    val logger = newLogger()
    val encodedName = "dynamic_pred_0"
    // Gobra's encoding of the value of `self` as a value of an interface type: the value in a box, and its type
    val boxed = App(DomainFun(Identifier("box_Poly[Ref]"), Seq(sorts.Ref), sorts.Ref), Seq(selfValue))
    val dynamicType = App(DomainFun(Identifier("Cell_deadbeef_T_Types[Types]"), Seq(), sorts.Int), Seq())
    val interfaceValue =
      App(DomainFun(Identifier("tuple2[Tuple2[Ref, Types]]"), Seq(sorts.Ref, sorts.Int), sorts.Ref), Seq(boxed, dynamicType))
    logger.registerPredicateAccess(
      ast.PredicateAccess(Seq(self), encodedName)(info = receiverInfo("Mem")), Seq(interfaceValue))
    logger.registerPredicateAccess(
      ast.PredicateAccess(Seq(self, self), encodedName)(info = receiverInfo("Owns")), Seq(interfaceValue, interfaceValue))

    assert(logger.formatBasicChunk(instance(encodedName, interfaceValue), stateWithSelf(), noPcs) == "self.Mem()")
    // and so is any other argument (see InterfaceValueFormattingTests)
    assert(logger.formatBasicChunk(instance(encodedName, interfaceValue, interfaceValue), stateWithSelf(), noPcs) ==
      "self.Owns(self)")
  }

  test("a function or predicate is named as the source of the logged member names it") {
    // A front end in whose source the name depends on where it is used, e.g. on how the file of the member imports
    // the package that declares it. The application that is recorded can be of another file, e.g. of the
    // postcondition of a function that the member calls.
    val user = ast.Method("user", Nil, Nil, Nil, Nil, None)()
    SymbExLogger.sourceNameInMember =
      Some((node, member) => SymbExLogger.sourceName(node).map(name => if (member == user) "pkg." + name else name))
    val (functionName, predicateName) = ("apply_deadbeef_F", "valid_deadbeef_F")
    val current = state(predicates = Seq(predicate(predicateName, Some("valid"))))

    Seq(user -> "pkg.", ast.Method("declarer", Nil, Nil, Nil, Nil, None)() -> "").foreach { case (member, qualifier) =>
      val logger = newLogger(member)
      logger.functionApps.update(functionTerm(functionName), application(functionName, Some("apply")))
      assert(logger.formatTerm(functionTerm(functionName), current, noPcs) == s"${qualifier}apply(7, 9)")
      assert(logger.formatBasicChunk(chunk(predicateName), current, noPcs) == s"${qualifier}valid(1) == UNIT")
      logger.registerPredicateAccess(access(predicateName, Some("valid")), Seq(IntLiteral(1)))
      assert(logger.formatBasicChunk(chunk(predicateName), current, noPcs) == s"${qualifier}valid(1) == UNIT")
    }
  }

  test("without a front end that reports receivers, a member is applied to all its arguments") {
    SymbExLogger.hasReceiver = None
    val logger = newLogger()
    val predicateName = "Mem_deadbeef_PMCell"
    val functionName = "Get_deadbeef_PMCell"
    val current = stateWithSelf(
      functions = Seq(memberFunction(functionName, receiverInfo("Get"))),
      predicates = Seq(memberPredicate(predicateName, receiverInfo("Mem"))))

    assert(logger.formatBasicChunk(instance(predicateName, selfValue), current, noPcs) == "Mem(self)")
    assert(logger.formatTerm(memberTerm(functionName), current, noPcs) == "Get(self, 7)")
  }
}

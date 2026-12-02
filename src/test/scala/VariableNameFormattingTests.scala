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
import viper.silicon.logger.records.data.{AfterExecuteRecord, BeginRecord}
import viper.silicon.state.{Heap, Identifier, State, Store}
import viper.silicon.state.terms.{BuiltinEquals, Forall, Implies, IntLiteral, Less, Not, Plus, Quantification, Term, True, Var, sorts}
import viper.silicon.verifier.Verifier
import viper.silver.ast

class VariableNameFormattingTests extends AnyFunSuite {
  override protected def withFixture(test: NoArgTest): Outcome = SymbExLogger.synchronized {
    val previousConfig = Verifier.config
    val previousFinder = SymbExLogger.sourceNameFinder
    val previousLoggers = SymbExLogger.loggers.keySet.toSet
    Verifier.config = new Config(Seq())
    SymbExLogger.sourceNameFinder = Some {
      case node: ast.Infoed => node.info.comment.headOption
      case _ => None
    }
    try super.withFixture(test)
    finally {
      SymbExLogger.sourceNameFinder = previousFinder
      SymbExLogger.loggers.keys.filterNot(previousLoggers.contains).toList.foreach { logger =>
        SymbExLogger.loggers.remove(logger)
      }
      Verifier.config = previousConfig
    }
  }

  private def declaration(encodedName: String, sourceName: String): ast.LocalVarDecl =
    ast.LocalVarDecl(encodedName, ast.Int)(info = ast.SimpleInfo(Seq(sourceName)))

  private def reference(encodedName: String, sourceName: String): ast.LocalVar =
    ast.LocalVar(encodedName, ast.Int)(info = ast.SimpleInfo(Seq(sourceName)))

  private def symbol(encodedName: String, version: String = "0"): Var =
    Var(Identifier(encodedName, "@", version), sorts.Int, false)

  private def newLogger(member: ast.Method = ast.Method("test", Nil, Nil, Nil, Nil, None)()): MemberSymbExLog = {
    val config = LogConfig.default()
    // Formatting and member registration do not require a path-condition stack.
    new MemberSymbExLog(SymbExLog(config), config, member, null)
  }

  // The states built here come without path conditions.
  private val noPcs = InsertionOrderedSet.empty[Term]

  private def pathConditions(terms: Term*): InsertionOrderedSet[Term] = InsertionOrderedSet(terms)

  private def state(bindings: (ast.AbstractLocalVar, Term)*): State =
    State(
      g = Store(bindings.map { case (variable, term) => variable -> (term, None) }),
      program = ast.Program(Nil, Nil, Nil, Nil, Nil, Nil)(),
      currentMember = None,
      currentBlock = None,
      predicateData = Map.empty,
      functionData = Map.empty)

  test("opening a member registers parameter, local declaration, and reference aliases") {
    val parameter = declaration("input_0", "input")
    val local = declaration("total_1", "total")
    val alias = reference("temporary_2", "total")
    val body = ast.Seqn(Seq(ast.LocalVarAssign(alias, parameter.localVar)()), Seq(local))()
    val member = ast.Method("test", Seq(parameter), Nil, Nil, Nil, Some(body))()
    val logger = newLogger(member)
    logger.openMemberScope()

    val inputTerm = symbol(parameter.name)
    val localTerm = symbol(local.name)
    val aliasTerm = symbol(alias.name)
    val current = state(parameter.localVar -> inputTerm, local.localVar -> localTerm, alias -> aliasTerm)
    logger.freshTerms.update(localTerm, IntLiteral(3))

    assert(logger.formatTerm(inputTerm, current, noPcs) == "input")
    assert(logger.formatTerm(localTerm, current, noPcs) == "total")
    assert(logger.formatTerm(aliasTerm, current, noPcs) == "total")
  }

  test("variable registration accepts ordinary and versioned local references") {
    val logger = newLogger()
    val local = reference("value_4", "value")
    val versioned = ast.LocalVarWithVersion("previous_5", ast.Int)(info = ast.SimpleInfo(Seq("previous")))
    logger.registerVariable(local)
    logger.registerVariable(versioned)

    assert(logger.variableName(local.name) == "value")
    assert(logger.variableName(versioned.name) == "previous")
  }

  test("missing source metadata preserves the encoded variable name") {
    val logger = newLogger()
    val local = ast.LocalVar("unmapped_12", ast.Int)()
    val term = symbol(local.name)
    logger.registerVariable(local)

    assert(logger.variableName(local.name) == local.name)
    assert(logger.formatTerm(term, state(local -> term), noPcs) == "unmapped_12")
  }

  test("versioned debugger variables retain names under their full verifier identifier") {
    val logger = newLogger()
    val versioned = ast.LocalVarWithVersion("value_4", ast.Int)(info = ast.SimpleInfo(Seq("value")))
    val term = Var(Identifier(versioned.name + "@worker"), sorts.Int, false)
    logger.registerVariable(versioned, term.id.name)

    assert(logger.formatTerm(term, state(), noPcs) == "value")
  }

  test("missing source-name callback preserves the encoded variable name") {
    SymbExLogger.sourceNameFinder = None
    val logger = newLogger()
    val local = reference("value_12", "value")
    val term = symbol(local.name)
    logger.registerVariable(local)

    assert(logger.variableName(local.name) == local.name)
    assert(logger.formatTerm(term, state(local -> term), noPcs) == "value_12")
  }

  test("source names containing underscores and numeric suffixes are preserved exactly") {
    val logger = newLogger()
    val local = reference("source_name_42_3", "source_name_42")
    val term = symbol(local.name)
    logger.registerVariable(local)

    assert(logger.formatTerm(term, state(local -> term), noPcs) == "source_name_42")
  }

  test("old and loop-entry values use the source variable name") {
    val logger = newLogger()
    val local = reference("count_6", "count")
    val term = symbol(local.name)
    logger.registerVariable(local)
    val current = state()

    assert(logger.formatTerm(term, current, noPcs) == "old(count)")
    assert(logger.formatTerm(term, current.copy(invariantContexts = Seq(Heap())), noPcs) == "in(count)")
  }

  test("quantifier declarations use source names for suffixed and plain identifiers") {
    val logger = newLogger()
    val variable = declaration("index_6", "index")
    logger.registerVariable(variable)
    val suffixed = symbol(variable.name)
    val plain = Var(Identifier(variable.name), sorts.Int, false)
    val quantified = Quantification(Forall, Seq(suffixed), True, Nil)

    assert(logger.formatQVar(suffixed) == "index int")
    assert(logger.formatQVar(plain) == "index int")
    assert(logger.formatTerm(plain, state(), noPcs) == "index")
    assert(logger.formatTerm(quantified, state(), noPcs) == "forall index int :: (true)")
  }

  test("store bindings sharing a symbolic term retain distinct source names") {
    val logger = newLogger()
    val left = reference("left_1", "left")
    val right = reference("right_2", "right")
    logger.registerVariables(ast.LocalVarAssign(right, left)())
    val shared = symbol(left.name)
    val current = state(left -> shared, right -> shared)
    val displayedNames = current.g.values.keys.map(variable => logger.variableName(variable.name)).toSet

    assert(displayedNames == Set("left", "right"))
    assert(logger.formatTerm(shared, current, noPcs) == "left")
  }

  test("temporaries of the encoding are printed as the program variable the path conditions equate them with") {
    val logger = newLogger()
    val pointer = reference("p_V0", "p")
    logger.registerVariable(pointer)
    val freshName = symbol("fn$$0")
    val bigN = symbol("N0")
    val variable = symbol(pointer.name)
    // fn$$0 is assigned to N0, and N0 to p: `N0 := fn$$0; p := N0`.
    val pcs = pathConditions(BuiltinEquals(bigN, freshName), BuiltinEquals(variable, bigN))
    val current = state(
      ast.LocalVar("fn$$0", ast.Int)() -> freshName, ast.LocalVar("N0", ast.Int)() -> bigN, pointer -> variable)

    assert(logger.formatTerm(bigN, current, pcs) == "p")
    // Through the other temporary.
    assert(logger.formatTerm(freshName, current, pcs) == "p")
    assert(logger.formatTerm(Plus(freshName, IntLiteral(1)), current, pcs) == "(p + 1)")
    // Without the equalities, the temporaries keep their names.
    assert(logger.formatTerm(bigN, current, noPcs) == "N0")
    assert(logger.formatTerm(freshName, current, noPcs) == "fn$$0")
  }

  test("a temporary equal to several program variables is printed as one that the store holds") {
    val logger = newLogger()
    val first = reference("d_V1", "d")
    val second = reference("e_V1", "e")
    logger.registerVariable(first)
    logger.registerVariable(second)
    val temporary = symbol("N6")
    val earlierSecond = symbol(second.name, "1")
    val laterFirst = symbol(first.name, "2")
    val laterSecond = symbol(second.name, "3")
    // `N6 := e; d := N6`, after which e is assigned again.
    val pcs = pathConditions(BuiltinEquals(temporary, earlierSecond), BuiltinEquals(laterFirst, temporary))

    assert(logger.formatTerm(temporary, state(first -> laterFirst, second -> laterSecond), pcs) == "d")
    assert(logger.formatTerm(temporary, state(first -> laterFirst, second -> earlierSecond), pcs) == "e")
    // No equal variable is in the store: the first one is used, and printed like any earlier version.
    assert(logger.formatTerm(temporary, state(second -> laterSecond), pcs) == "old(e)")
  }

  test("temporaries without an equal program variable, and program variables, keep their own names") {
    val logger = newLogger()
    val left = reference("x_V0", "x")
    val right = reference("y_V0", "y")
    logger.registerVariable(left)
    logger.registerVariable(right)
    val temporary = symbol("N3")
    val otherTemporary = symbol("fn$$1")
    val leftTerm = symbol(left.name)
    val rightTerm = symbol(right.name)
    val assignedToField = symbol("N5")
    // The value of a field, which is printed as that field. The logger has not recorded any field holding it.
    val unknownFieldValue = symbol("$t")
    val current = state(ast.LocalVar("N3", ast.Int)() -> temporary, ast.LocalVar("N5", ast.Int)() -> assignedToField,
      left -> leftTerm, right -> rightTerm)
    val pcs = pathConditions(
      // A temporary whose only equal variable cannot be printed.
      BuiltinEquals(unknownFieldValue, assignedToField),
      // Temporaries that are only equal to each other, or to a term that is not a variable.
      BuiltinEquals(temporary, otherTemporary), BuiltinEquals(otherTemporary, temporary),
      BuiltinEquals(temporary, Plus(leftTerm, IntLiteral(1))),
      // Equalities below the top level are not facts about the temporary.
      Implies(Less(leftTerm, IntLiteral(0)), BuiltinEquals(temporary, leftTerm)),
      Not(BuiltinEquals(temporary, rightTerm)),
      // Program variables are not renamed after variables they equal.
      BuiltinEquals(rightTerm, leftTerm))

    assert(logger.formatTerm(temporary, current, pcs) == "N3")
    assert(logger.formatTerm(assignedToField, current, pcs) == "N5")
    assert(logger.formatTerm(leftTerm, current, pcs) == "x")
    assert(logger.formatTerm(rightTerm, current, pcs) == "y")
  }

  test("the result of a call is printed as the variable of the caller that it is assigned to") {
    val logger = newLogger()
    // The result parameter of the callee and the variable of the caller. The executor registers both names, and
    // makes up the result of the call under the name of the result parameter.
    val resultParameter = declaration("res_V0", "res")
    val assigned = reference("r_V0", "r")
    logger.registerVariable(resultParameter)
    logger.registerVariable(assigned)
    val result = symbol(resultParameter.name, "6")
    val variable = symbol(assigned.name, "9")
    logger.registerCallResult(result, call(Some("callee")), Nil, 0)
    // `N0 := callee(); r := N0`: the call binds its target to the result, and the assignment adds an equality.
    val pcs = pathConditions(BuiltinEquals(variable, result), Less(IntLiteral(0), result))
    val current = state(ast.LocalVar("N0", ast.Int)() -> result, assigned -> variable)

    assert(logger.formatTerm(result, current, pcs) == "r")
    // e.g. the postcondition `res > 0` of the callee
    assert(logger.formatTerm(Less(IntLiteral(0), result), current, pcs) == "(0 < r)")
    assert(logger.formatTerm(BuiltinEquals(variable, result), current, pcs) == "(r == r)")
  }

  /** A call of `callee_F` at line 12, column 8 of the source, which the source calls `sourceName`. */
  private def call(sourceName: Option[String], arguments: Seq[ast.Exp] = Nil, results: Int = 1): ast.MethodCall =
    ast.MethodCall("callee_F", arguments, (0 until results).map(index => ast.LocalVar(s"N$index", ast.Int)()))(
      ast.TranslatedPosition(ast.SourcePosition(Paths.get("calls.gobra"), 12, 8)),
      sourceName.fold[ast.Info](ast.NoInfo)(name => ast.SimpleInfo(Seq(name))), ast.NoTrafos)

  test("the result of a call that no variable holds is named after the call") {
    val logger = newLogger()
    val resultParameter = declaration("res_V0", "res")
    val argument = reference("x_V0", "x")
    logger.registerVariable(resultParameter)
    logger.registerVariable(argument)
    val result = symbol(resultParameter.name, "6")
    val argumentValue = symbol(argument.name, "1")
    // `g(callee(7, x))`: the call binds a temporary to the result, which is not assigned to a variable
    logger.registerCallResult(result, call(Some("callee"), Seq(ast.IntLit(7)(), argument)), Seq(IntLiteral(7), argumentValue), 0)
    val current = state(ast.LocalVar("N0", ast.Int)() -> result, argument -> argumentValue)

    assert(logger.formatTerm(result, current, noPcs) == "calleeと7ととxと_12_8")
    assert(logger.formatTerm(Less(IntLiteral(0), result), current, noPcs) == "(0 < calleeと7ととxと_12_8)")
    // the line of the call defines the name
    assert(logger.auxiliaryAssigns(12).toSeq == Seq("calleeと7ととxと_12_8 = callee(7, x)"))
    // a temporary that the result is assigned to, e.g. for a result that the source discards, is that result
    val temporary = symbol("N5")
    assert(logger.formatTerm(temporary, current, pathConditions(BuiltinEquals(temporary, result))) ==
      "calleeと7ととxと_12_8")
    // The result keeps its name when the argument is assigned again, and so is printed in another way.
    val later = state(ast.LocalVar("N0", ast.Int)() -> result, argument -> symbol(argument.name, "2"))
    assert(logger.formatTerm(result, later, noPcs) == "calleeと7ととxと_12_8")
    assert(logger.auxiliaryAssigns(12).size == 1)
  }

  test("the result of a call that binds a variable of the member is printed as that variable") {
    val logger = newLogger()
    // e.g. in the proof that a method implements a method of an interface: the result variable of the proof is
    // the target of the call of the method, without an assignment
    val resultParameter = declaration("res_V0", "res")
    val target = reference("out_V0", "out")
    logger.registerVariable(resultParameter)
    logger.registerVariable(target)
    val result = symbol(resultParameter.name, "6")
    logger.registerCallResult(result, call(Some("callee")), Nil, 0)

    assert(logger.formatTerm(result, state(target -> result), noPcs) == "out")
    assert(logger.auxiliaryAssigns.isEmpty)
    // a temporary of the encoding as the target does not hold the result for the source
    assert(logger.formatTerm(result, state(ast.LocalVar("N0", ast.Int)() -> result), noPcs) == "calleeとと_12_8")
  }

  test("each of several results of a call that no variable holds has a name of its own") {
    val logger = newLogger()
    val first = declaration("res_V0", "res")
    val second = declaration("err_V0", "err")
    logger.registerVariable(first)
    logger.registerVariable(second)
    val (firstResult, secondResult) = (symbol(first.name, "6"), symbol(second.name, "7"))
    val twoResults = call(Some("callee"), results = 2)
    logger.registerCallResult(firstResult, twoResults, Nil, 0)
    logger.registerCallResult(secondResult, twoResults, Nil, 1)
    val current = state(ast.LocalVar("N0", ast.Int)() -> firstResult, ast.LocalVar("N1", ast.Int)() -> secondResult)

    // after the call and the callee's result parameter
    assert(logger.formatTerm(firstResult, current, noPcs) == "calleeとととres_12_8")
    assert(logger.formatTerm(secondResult, current, noPcs) == "calleeとととerr_12_8")
    // the definition of a name has `_` for the other result
    assert(logger.auxiliaryAssigns(12).toSeq ==
      Seq("calleeとととres_12_8, _ = callee()", "_, calleeとととerr_12_8 = callee()"))
  }

  test("the result of a callee without a name in the source keeps the name of the result parameter") {
    val logger = newLogger()
    val resultParameter = declaration("res_V0", "res")
    logger.registerVariable(resultParameter)
    val result = symbol(resultParameter.name, "6")
    logger.registerCallResult(result, call(None), Nil, 0)

    assert(logger.formatTerm(result, state(ast.LocalVar("N0", ast.Int)() -> result), noPcs) == "res")
    assert(logger.auxiliaryAssigns.isEmpty)
  }

  test("a value under the name of a result parameter that no call returned keeps its name") {
    val logger = newLogger()
    // e.g. the result parameter of the member itself, which its body assigns to
    val resultParameter = declaration("res_V0", "res")
    val local = reference("r_V0", "r")
    logger.registerVariable(resultParameter)
    logger.registerVariable(local)
    val result = symbol(resultParameter.name, "6")
    val variable = symbol(local.name, "9")
    val pcs = pathConditions(BuiltinEquals(variable, result))

    assert(logger.formatTerm(result, state(resultParameter.localVar -> result, local -> variable), pcs) == "res")
  }

  /** A position in the source. */
  private def at(line: Int, column: Int): ast.Position =
    ast.TranslatedPosition(ast.SourcePosition(Paths.get("copies.gobra"), line, column))

  /** A member with the parameter `x` and the variable of its body that the source assigns in place of `x`, as a
    * front end encodes them that copies the parameter when the body starts: `x_V0_CN0 := x_V0`. */
  private class CopiedParameter {
    val parameter: ast.LocalVarDecl = declaration("x_V0", "x")
    val copy: ast.LocalVarDecl = declaration("x_V0_CN0", "x")
    val other: ast.LocalVarDecl = declaration("y_V1", "y")
    /** The copy, which has the position of the parameter. */
    val copied: ast.LocalVarAssign = ast.LocalVarAssign(copy.localVar, parameter.localVar)(pos = at(18, 8))
    private val member =
      ast.Method("test", Seq(parameter), Nil, Nil, Nil, Some(ast.Seqn(Seq(copied), Seq(copy, other))()))()
    val logger: MemberSymbExLog = newLogger(member)
    logger.openMemberScope()

    /** The value of the parameter. */
    val value: Var = symbol(parameter.name, "1")
    /** What the variable of the body got from the parameter, and what the source assigns to it later. */
    val (entryValue, assigned) = (symbol(copy.name, "3"), symbol(copy.name, "4"))
    /** A precondition: `0 < x`. */
    val precondition: Term = Less(IntLiteral(0), value)
    /** The path conditions after the copy: an assignment defines what its variable gets. */
    val pcs: InsertionOrderedSet[Term] = pathConditions(precondition, BuiltinEquals(entryValue, value))
    val afterCopy: State = state(parameter.localVar -> value, copy.localVar -> entryValue)
    /** The state after the source has assigned to `x`. */
    val afterAssignment: State = state(parameter.localVar -> value, copy.localVar -> assigned)

    /** The executor records the state after each statement: here, after the copy. */
    def copyParameter(): Unit = logger.populateSnaps(afterCopy, copied)
  }

  test("a parameter that the body copies is printed as what its variable of the body got from it") {
    val f = new CopiedParameter
    f.copyParameter()

    // as long as the variable has that value, both are the variable of the source
    assert(f.logger.formatTerm(f.value, f.afterCopy, f.pcs) == "x")
    assert(f.logger.formatTerm(f.entryValue, f.afterCopy, f.pcs) == "x")
    assert(f.logger.auxiliaryAssigns.isEmpty)
    // After the source has assigned the variable, e.g. `x = 5`, its name stands for the new value. The parameter
    // is the value that the variable had before, which has a name of its own.
    assert(f.logger.formatTerm(f.assigned, f.afterAssignment, f.pcs) == "x")
    assert(f.logger.formatTerm(f.entryValue, f.afterAssignment, f.pcs) == "x_18_8")
    assert(f.logger.formatTerm(f.value, f.afterAssignment, f.pcs) == "x_18_8")
    assert(f.logger.formatTerm(f.precondition, f.afterAssignment, f.pcs) == "(0 < x_18_8)")
    // the line of the parameter defines the name
    assert(f.logger.auxiliaryAssigns(18).toSeq == Seq("x_18_8 = x"))
  }

  test("the copy of a parameter into its variable of the body is not shown as a condition") {
    val f = new CopiedParameter
    f.copyParameter()
    val copy = BuiltinEquals(f.entryValue, f.value)

    // it would compare the variable with itself, or the name of its earlier value with itself
    assert(!f.logger.isPCVisible(copy, f.afterCopy, f.pcs))
    assert(!f.logger.isPCVisible(copy, f.afterAssignment, f.pcs))
    assert(f.logger.formatPCs(noPcs, f.pcs, f.afterCopy) == Seq("(0 < x)"))
    assert(f.logger.formatPCs(noPcs, f.pcs, f.afterAssignment) == Seq("(0 < x_18_8)"))
  }

  test("before it is copied, a parameter is printed by its name") {
    val f = new CopiedParameter
    f.copyParameter()
    // The state in which the variable of the body is declared and not assigned yet: the path conditions do not
    // define what it gets from the parameter, which is the only variable with the value of the source variable.
    val declared = state(f.parameter.localVar -> f.value, f.copy.localVar -> symbol(f.copy.name, "2"))

    assert(f.logger.formatTerm(f.precondition, declared, pathConditions(f.precondition)) == "(0 < x)")
    assert(f.logger.auxiliaryAssigns.isEmpty)
  }

  test("an assignment of a parameter to another variable of the source is not a copy of the parameter") {
    val f = new CopiedParameter
    // `y := x_V0`: the variables have different names in the source
    val assignment = ast.LocalVarAssign(f.other.localVar, f.parameter.localVar)(pos = at(19, 2))
    val otherValue = symbol(f.other.name, "5")
    val pcs = pathConditions(BuiltinEquals(otherValue, f.value))
    val afterIt = state(f.parameter.localVar -> f.value, f.other.localVar -> otherValue)
    f.logger.populateSnaps(afterIt, assignment)
    val afterNextAssignment = state(f.parameter.localVar -> f.value, f.other.localVar -> symbol(f.other.name, "6"))

    assert(f.logger.isPCVisible(BuiltinEquals(otherValue, f.value), afterIt, pcs))
    assert(f.logger.formatTerm(BuiltinEquals(otherValue, f.value), afterIt, pcs) == "(y == x)")
    assert(f.logger.formatTerm(f.value, afterNextAssignment, pcs) == "x")
  }

  test("a variable of the body that has the parameter's own value is not told from the parameter") {
    val f = new CopiedParameter
    // an executor that does not make up a value for the variable that is assigned: both variables have one value
    f.logger.populateSnaps(state(f.parameter.localVar -> f.value, f.copy.localVar -> f.value), f.copied)

    assert(f.logger.formatTerm(f.value, f.afterAssignment, f.pcs) == "x")
    assert(f.logger.auxiliaryAssigns.isEmpty)
  }

  test("the copies of parameters are cleared when the maps of a member reset") {
    val f = new CopiedParameter
    f.copyParameter()
    assert(f.logger.formatTerm(f.value, f.afterAssignment, f.pcs) == "x_18_8")

    f.logger.resetMaps()
    assert(f.logger.formatTerm(f.value, f.afterAssignment, f.pcs) == "x")
  }

  test("what a result has when the body starts is not shown") {
    val result = declaration("res_V0", "res")
    val member = ast.Method("test", Nil, Seq(result), Nil, Nil, Some(ast.Seqn(Nil, Nil)()))()
    val logger = newLogger(member)
    logger.openMemberScope()
    val initial = symbol(result.name, "1")
    val start = state(result.localVar -> initial)
    // e.g. the zero value that a front end gives the result, which no variable of the source has
    val isZero = BuiltinEquals(initial, IntLiteral(0))
    assert(logger.isPCVisible(isZero, start, noPcs))

    // the executor starts the body
    logger.openScope(new BeginRecord(member, start, null))
    assert(!logger.isPCVisible(isZero, start, noPcs))
    // what the body assigns to the result is shown
    assert(logger.isPCVisible(BuiltinEquals(symbol(result.name, "5"), IntLiteral(0)), start, noPcs))
  }

  test("what the variable has that the source assigns in place of a result is shown from its declaration on") {
    val result = declaration("res_V0", "res")
    val copy = declaration("res_V0_CN1", "res")
    val otherResult = declaration("out_V0", "out")
    val local = declaration("y_V1", "y")
    // Where the body returns, the results are assigned: `res` from the variable that the source assigns in its
    // place, and the other one from a variable of the source with another name.
    val body = ast.Seqn(Seq(
      ast.LocalVarAssign(otherResult.localVar, local.localVar)(),
      ast.LocalVarAssign(result.localVar, copy.localVar)()), Seq(copy, local))()
    val logger = newLogger(ast.Method("test", Nil, Seq(result, otherResult), Nil, Nil, Some(body))())
    logger.openMemberScope()
    val (declaredCopy, declaredLocal) = (symbol(copy.name, "2"), symbol(local.name, "3"))
    // as the executor does when it declares the variables
    logger.ignoreTerm(declaredCopy)
    logger.ignoreTerm(declaredLocal)
    val current = state(copy.localVar -> declaredCopy, local.localVar -> declaredLocal)
    def isZero(value: Term): Term = BuiltinEquals(value, IntLiteral(0))

    // e.g. the zero value of a named result: the result has it in the source until it is assigned
    assert(logger.isPCVisible(isZero(declaredCopy), current, noPcs))
    assert(logger.formatTerm(isZero(declaredCopy), current, noPcs) == "(res == 0)")
    // what any other variable has when it is declared is replaced by its first assignment
    assert(!logger.isPCVisible(isZero(declaredLocal), current, noPcs))

    // the variables are those of the member, also after its maps reset
    logger.resetMaps()
    val (declaredAgain, localAgain) = (symbol(copy.name, "7"), symbol(local.name, "8"))
    logger.ignoreTerm(declaredAgain)
    logger.ignoreTerm(localAgain)
    assert(logger.isPCVisible(isZero(declaredAgain), current, noPcs))
    assert(!logger.isPCVisible(isZero(localAgain), current, noPcs))
  }

  /** The record of the state after `statement`, as the executor logs it with the path conditions of that state. */
  private def after(statement: ast.Stmt, state: State, conditions: InsertionOrderedSet[Term]): AfterExecuteRecord =
    new AfterExecuteRecord(statement, state, null) {
      override val pcs: InsertionOrderedSet[Term] = conditions
    }

  test("an assignment of a variable to itself does not make its value an earlier one") {
    val logger = newLogger()
    logger.openMemberScope()
    val variable = reference("res_V0_CN1", "res")
    logger.registerVariable(variable)
    val assigned = ast.LocalVarAssign(variable, ast.IntLit(3)())(pos = at(4, 2))
    // e.g. Gobra's encoding of `return res` for a result with a name
    val toItself = ast.LocalVarAssign(variable, variable)(pos = at(5, 2))
    // The executor makes up a value for every assignment, and defines it by a path condition.
    val (value, sameValue) = (symbol(variable.name, "1"), symbol(variable.name, "2"))
    val pcs = pathConditions(BuiltinEquals(value, IntLiteral(3)), BuiltinEquals(sameValue, value))
    val afterIt = state(variable -> sameValue)
    // it records the state after each statement, and logs it
    logger.populateSnaps(state(variable -> value), assigned)
    logger.populateSnaps(afterIt, toItself)
    logger.closeScope(logger.openScope(after(toItself, afterIt, pcs)))

    // the variable has the value that it had: nothing is said about an earlier value of it
    assert(logger.formatTerm(value, afterIt, pcs) == "res")
    assert(logger.formatTerm(sameValue, afterIt, pcs) == "res")
    assert(!logger.isPCVisible(BuiltinEquals(sameValue, value), afterIt, pcs))
    assert(logger.formatPCs(noPcs, pcs, afterIt) == Seq("(res == 3)"))
    assert(logger.auxiliaryAssigns.isEmpty)
    // Once the variable is assigned another value, the one that it had before and after the assignment to itself
    // has one name.
    val later = state(variable -> symbol(variable.name, "3"))
    assert(logger.formatTerm(value, later, pcs) == "res_5_2")
    assert(logger.formatTerm(sameValue, later, pcs) == "res_5_2")
    assert(logger.auxiliaryAssigns.keySet == Set[Integer](5))
    assert(logger.auxiliaryAssigns(5).toSeq == Seq("res_5_2 = res"))
  }

  test("a parameter is printed as what its variable of the body has after that is assigned to itself") {
    val f = new CopiedParameter
    f.copyParameter()
    // `x_V0_CN0 := x_V0_CN0`, e.g. for `x = x`
    val toItself = ast.LocalVarAssign(f.copy.localVar, f.copy.localVar)(pos = at(19, 2))
    val sameValue = symbol(f.copy.name, "5")
    val pcs = f.pcs + BuiltinEquals(sameValue, f.entryValue)
    val afterIt = state(f.parameter.localVar -> f.value, f.copy.localVar -> sameValue)
    f.logger.populateSnaps(afterIt, toItself)
    f.logger.closeScope(f.logger.openScope(after(toItself, afterIt, pcs)))

    assert(f.logger.formatTerm(f.value, afterIt, pcs) == "x")
    assert(f.logger.formatPCs(noPcs, pcs, afterIt) == Seq("(0 < x)"))
    assert(f.logger.auxiliaryAssigns.isEmpty)
  }

  test("an assignment of a variable to another variable is not an assignment to itself") {
    val logger = newLogger()
    logger.openMemberScope()
    val (left, right) = (reference("y_V1", "y"), reference("x_V0", "x"))
    logger.registerVariable(left)
    logger.registerVariable(right)
    val assignment = ast.LocalVarAssign(left, right)(pos = at(5, 2))
    val (leftValue, rightValue) = (symbol(left.name, "2"), symbol(right.name, "1"))
    val pcs = pathConditions(BuiltinEquals(leftValue, rightValue))
    val afterIt = state(left -> leftValue, right -> rightValue)
    logger.populateSnaps(afterIt, assignment)
    logger.closeScope(logger.openScope(after(assignment, afterIt, pcs)))

    assert(logger.formatPCs(noPcs, pcs, afterIt) == Seq("(y == x)"))
    // x is assigned again: y still has the value that x had
    val later = state(left -> leftValue, right -> symbol(right.name, "3"))
    assert(logger.formatTerm(rightValue, later, pcs) == "x_5_2")
    assert(logger.formatTerm(leftValue, later, pcs) == "y")
  }

  /** A result that the source does not name: the front end has no name for it. */
  private def unnamedResult(encodedName: String): ast.LocalVarDecl = ast.LocalVarDecl(encodedName, ast.Int)()

  /** The logger of a member with these results and local variables, opened. */
  private def loggerOf(results: Seq[ast.LocalVarDecl], locals: Seq[ast.LocalVarDecl] = Nil): MemberSymbExLog = {
    val logger = newLogger(ast.Method("test", Nil, results, Nil, Nil, Some(ast.Seqn(Nil, locals)()))())
    logger.openMemberScope()
    logger
  }

  test("a result without a name in the source is called result") {
    val result = unnamedResult("P0_PO0")
    val logger = loggerOf(Seq(result))
    // e.g. what `return 1` assigns
    val returned = symbol(result.name, "4")

    assert(logger.variableName(result.name) == "result")
    assert(logger.formatTerm(BuiltinEquals(returned, IntLiteral(1)), state(result.localVar -> returned), noPcs) ==
      "(result == 1)")
    // the name is that of the member's result, also after its maps reset
    logger.resetMaps()
    assert(logger.variableName(result.name) == "result")
  }

  test("several results without a name in the source are called by their index") {
    val named = declaration("err_V0", "err")
    val logger = loggerOf(Seq(unnamedResult("P0_PO0"), unnamedResult("P1_PO0")))
    assert(Seq("P0_PO0", "P1_PO0").map(logger.variableName) == Seq("result0", "result1"))

    // a result that has a name keeps it
    val mixed = loggerOf(Seq(unnamedResult("P0_PO0"), named))
    assert(Seq("P0_PO0", named.name).map(mixed.variableName) == Seq("result0", "err"))
  }

  test("a result without a name is not called as a variable of the member is in the source") {
    val result = unnamedResult("P0_PO0")
    // the body has its own variable `result`
    val local = declaration("result_V1", "result")
    val logger = loggerOf(Seq(result), Seq(local))
    val (returned, localValue) = (symbol(result.name, "4"), symbol(local.name, "2"))
    val current = state(result.localVar -> returned, local.localVar -> localValue)

    assert(logger.variableName(result.name) == "result_")
    // `return result + 1`
    assert(logger.formatTerm(BuiltinEquals(returned, Plus(localValue, IntLiteral(1))), current, noPcs) ==
      "(result_ == (result + 1))")
    // every name that the source has is left to its variable
    val both = loggerOf(Seq(result), Seq(local, declaration("r_V2", "result_")))
    assert(both.variableName(result.name) == "result__")
    val indexed = loggerOf(Seq(result, unnamedResult("P1_PO0")), Seq(declaration("r_V1", "result1")))
    assert(Seq("P0_PO0", "P1_PO0").map(indexed.variableName) == Seq("result0", "result1_"))
  }

  test("without a front end that names variables, a result keeps its encoded name") {
    SymbExLogger.sourceNameFinder = None
    val logger = loggerOf(Seq(unnamedResult("P0_PO0")))

    assert(logger.variableName("P0_PO0") == "P0_PO0")
  }

  test("the results of a call without names in the source are called by their index in the call") {
    // The member has one result without a name, and so has the first result parameter of the callee, under the
    // same encoded name: the results of the callee are those of a call with two results.
    val logger = loggerOf(Seq(unnamedResult("P0_PO0")))
    val (firstResult, secondResult) = (symbol("P0_PO0", "6"), symbol("P1_PO0", "7"))
    val twoResults = call(Some("callee"), results = 2)
    logger.registerCallResult(firstResult, twoResults, Nil, 0)
    logger.registerCallResult(secondResult, twoResults, Nil, 1)
    val current = state(ast.LocalVar("N0", ast.Int)() -> firstResult, ast.LocalVar("N1", ast.Int)() -> secondResult)

    assert(logger.formatTerm(firstResult, current, noPcs) == "calleeとととresult0_12_8")
    assert(logger.formatTerm(secondResult, current, noPcs) == "calleeとととresult1_12_8")
    assert(logger.auxiliaryAssigns(12).toSeq ==
      Seq("calleeとととresult0_12_8, _ = callee()", "_, calleeとととresult1_12_8 = callee()"))
    // the member's own result
    assert(logger.variableName("P0_PO0") == "result")
  }

  test("the results of calls are cleared when the maps of a member reset") {
    val logger = newLogger()
    val resultParameter = declaration("res_V0", "res")
    val assigned = reference("r_V0", "r")
    logger.registerVariable(resultParameter)
    logger.registerVariable(assigned)
    val result = symbol(resultParameter.name, "6")
    val variable = symbol(assigned.name, "9")
    logger.registerCallResult(result, call(Some("callee")), Nil, 0)
    val pcs = pathConditions(BuiltinEquals(variable, result))
    val current = state(resultParameter.localVar -> result, assigned -> variable)
    assert(logger.formatTerm(result, current, pcs) == "r")

    logger.resetMaps()
    logger.registerVariable(resultParameter)
    assert(logger.formatTerm(result, current, pcs) == "res")
  }

  test("variable names are isolated per member and cleared when its maps reset") {
    val first = newLogger()
    val second = newLogger()
    first.registerVariable(reference("value_0", "first"))
    assert(second.variableName("value_0") == "value_0")
    second.registerVariable(reference("value_0", "second"))

    assert(first.variableName("value_0") == "first")
    assert(second.variableName("value_0") == "second")
    first.resetMaps()
    assert(first.variableName("value_0") == "value_0")
    assert(second.variableName("value_0") == "second")
  }

  test("resetting logger maps retains names declared by its member") {
    val parameter = declaration("input_0", "input")
    val member = ast.Method("test", Seq(parameter), Nil, Nil, Nil, None)()
    val logger = newLogger(member)
    logger.openMemberScope()
    logger.registerVariable(reference("temporary_1", "temporary"))
    logger.resetMaps()

    assert(logger.variableName(parameter.name) == "input")
    assert(logger.variableName("temporary_1") == "temporary_1")
  }
}

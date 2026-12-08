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
import viper.silicon.logger.{LogConfig, MemberSymbExLog, SymbExLog, SymbExLogger, VariableRole}
import viper.silicon.logger.records.data.AfterExecuteRecord
import viper.silicon.resources.FieldID
import viper.silicon.state.{BasicChunk, BasicChunkIdentifier, Heap, Identifier, QuantifiedFieldChunk, State, Store}
import viper.silicon.state.terms.{And, App, AtLeast, BuiltinEquals, DomainFun, Forall, FractionPermLiteral, FullPerm, HeapDepFun, Implies, IntLiteral, Ite, Lookup, NoPerm, Not, Null, PermAtMost, PermLess, Quantification, Term, Var, sorts}
import viper.silicon.state.terms.predef.`?r`
import viper.silicon.verifier.Verifier
import viper.silver.ast
import viper.silver.utility.Common.Rational

/** How the logger prints the references of a front end that encodes the pointers of the source as references and
  * some of its variables by their address ([[SymbExLogger.variableRole]], [[SymbExLogger.isPointerTarget]]). */
class PointerTargetFormattingTests extends AnyFunSuite {
  /** The variable `p` has the value of a source variable, a pointer. */
  private val p = ast.LocalVarDecl("p", ast.Ref)()
  /** The variable `x` has the address of a source variable: the value of that variable is in the heap. */
  private val x = ast.LocalVarDecl("x", ast.Ref)()
  /** A function that stands for a source variable, of which it has the address, at the position at which the
    * source declares the variable. */
  private val global = ast.Function("g_G", Nil, ast.Ref, Nil, Nil, None)(pos = at(1, 5))
  /** A function that stands for a source variable, of which it has the value. */
  private val constant = ast.Function("c_G", Nil, ast.Ref, Nil, Nil, None)()
  /** A function that stands for a variable that the source has no name for, e.g. one that Go declares as `_`. */
  private val unnamed = ast.Function("n_G", Nil, ast.Ref, Nil, Nil, None)()
  /** A function of the source. */
  private val function = ast.Function("f_F", Nil, ast.Ref, Nil, Nil, None)()
  /** The field that holds the target of a pointer. */
  private val cell = ast.Field("cell", ast.Ref)()
  /** A field of the encoding that holds something else for a reference, e.g. the contents of a map. */
  private val contents = ast.Field("contents", ast.Int)()

  /** A parameter or a result of the member that the source knows as the variable of which `x` has the address:
    * the front end has the source assign `x` in its place. */
  private val ofMember = ast.LocalVarDecl("x_V0", ast.Ref)()

  private val sourceNames =
    Map("g_G" -> "g", "c_G" -> "c", "f_F" -> "f", "x" -> "x", "x_V0" -> "x", "ShStructget0of2" -> "inner")
  private val roles = Map[String, VariableRole](
    "x" -> VariableRole.Address, "p" -> VariableRole.Value, "g_G" -> VariableRole.Address, "c_G" -> VariableRole.Value,
    "n_G" -> VariableRole.Value)

  /** The name of the variable or function that `node` declares or uses. */
  private def encodedName(node: ast.Node): Option[String] = node match {
    case declaration: ast.LocalVarDecl => Some(declaration.name)
    case local: ast.AbstractLocalVar => Some(local.name)
    case function: ast.Function => Some(function.name)
    case call: ast.FuncApp => Some(call.funcname)
    case field: ast.DomainFuncApp => Some(field.funcname)
    case _ => None
  }

  override protected def withFixture(test: NoArgTest): Outcome = SymbExLogger.synchronized {
    val previousConfig = Verifier.config
    val previousFinder = SymbExLogger.sourceNameFinder
    val previousRole = SymbExLogger.variableRole
    val previousTarget = SymbExLogger.isPointerTarget
    val previousLoggers = SymbExLogger.loggers.keySet.toSet
    Verifier.config = new Config(Seq())
    SymbExLogger.sourceNameFinder = Some(node => encodedName(node).flatMap(sourceNames.get))
    SymbExLogger.variableRole = Some(node => encodedName(node).flatMap(roles.get))
    SymbExLogger.isPointerTarget = Some(_ == cell)
    try super.withFixture(test)
    finally {
      SymbExLogger.sourceNameFinder = previousFinder
      SymbExLogger.variableRole = previousRole
      SymbExLogger.isPointerTarget = previousTarget
      SymbExLogger.loggers.keys.filterNot(previousLoggers.contains).toList.foreach { logger =>
        SymbExLogger.loggers.remove(logger)
      }
      Verifier.config = previousConfig
    }
  }

  // The fixture's state comes without path conditions.
  private val noPcs = InsertionOrderedSet.empty[Term]

  private class Fixture(member: ast.Method = ast.Method("test", Nil, Nil, Nil, Nil, None)()) {
    /** The value of `p`. */
    val pointer = Var(Identifier("p", "@", "0"), sorts.Ref, false)
    /** What `x` has: the address of the source variable. */
    val address = Var(Identifier("x", "@", "0"), sorts.Ref, false)
    val state = State(
      g = Store(Seq[(ast.AbstractLocalVar, (Term, Option[ast.Exp]))](
        p.localVar -> (pointer, None), x.localVar -> (address, None))),
      program = ast.Program(Nil, Seq(cell, contents), Seq(global, constant, unnamed, function), Nil, Nil, Nil)(),
      currentMember = None,
      currentBlock = None,
      predicateData = Map.empty,
      functionData = Map.empty)
    private val config = LogConfig.default()
    // Formatting does not inspect the member's path-condition stack.
    val logger = new MemberSymbExLog(SymbExLog(config), config, member, null)
    // as the executor does when it declares the variables
    Seq(p, x).foreach(declaration => logger.registerVariable(declaration))

    /** The chunk of `field` for `receiver`, which holds `value`. */
    def chunk(receiver: Term, value: Term = IntLiteral(0), field: ast.Field = cell): BasicChunk =
      BasicChunk(FieldID, BasicChunkIdentifier(field.name), Seq(receiver), None, value, None, FullPerm, None)

    /** A value that a chunk holds, i.e. a snapshot. */
    def value(id: Int): Var = Var(Identifier("$t", "@", id.toString), sorts.Ref, false)

    /** An application of `function`, as the evaluator records it. */
    def application(function: ast.Function): Term = {
      val term = App(HeapDepFun(Identifier(function.name), Seq(sorts.Snap), sorts.Ref), Seq(viper.silicon.state.terms.Unit))
      logger.functionApps.update(term, ast.FuncApp(function, Nil)())
      term
    }

    def shown(chunk: BasicChunk, in: State = state): String = logger.formatBasicChunk(chunk, in, noPcs)
  }

  test("the target of a pointer is printed as its dereference") {
    val f = new Fixture

    assert(f.logger.formatTerm(f.pointer, f.state, noPcs) == "p")
    assert(f.shown(f.chunk(f.pointer)) == "*p")
  }

  test("a permission is written with a pointer to its location") {
    val f = new Fixture
    def field(base: Term): Term = App(DomainFun(Identifier("ShStructget0of2"), Seq(sorts.Ref), sorts.Ref), Seq(base))
    def half(chunk: BasicChunk): BasicChunk = chunk.withPerm(FractionPermLiteral(Rational(1, 2)), None)
    // x holds a pointer to a pointer, and p points to a struct
    val ofVariable = f.chunk(f.address, f.value(1))
    val ofTarget = f.chunk(f.value(1), f.value(2))
    val ofTargetOfTarget = f.chunk(f.value(2))
    val ofPointer = f.chunk(f.pointer, f.value(3))
    val chunks = Seq(
      ofVariable, ofTarget, ofTargetOfTarget, ofPointer, half(ofPointer),
      f.chunk(field(f.pointer)), f.chunk(field(f.address)), f.chunk(field(f.value(3))),
      // without an expression of the source: a field that does not hold the target of a pointer
      f.chunk(f.pointer, field = contents))
    val state = f.state.copy(h = Heap(chunks))

    assert(f.logger.formatChunks(chunks, state, noPcs) == Seq(
      "acc(&x)", "acc(x)", "acc(*x)", "acc(p)", "acc(p, 1/2)",
      "acc(&p.#0)", "acc(&x.#0)", "acc(&(*p).#0)",
      s"acc({${f.pointer}}#contents)"))
    // in a path condition, the same locations stand for the values that they hold
    assert(chunks.take(4).map(f.shown(_, state)) == Seq("x", "*x", "**x", "*p"))
  }

  test("a variable with the address of a source variable is printed as that address, and its target as the variable") {
    val f = new Fixture

    assert(f.logger.formatTerm(f.address, f.state, noPcs) == "&x")
    assert(f.shown(f.chunk(f.address)) == "x")
    // the pointer is compared with the address, not with the value of the variable
    assert(f.logger.formatTerm(BuiltinEquals(f.pointer, f.address), f.state, noPcs) == "(p == &x)")
  }

  test("a value that the heap holds is a pointer to the dereference of its location") {
    val f = new Fixture
    // x holds a pointer, and so does its target
    val ofVariable = f.chunk(f.address, f.value(1))
    val ofTarget = f.chunk(f.value(1), f.value(2))
    val ofTargetOfTarget = f.chunk(f.value(2))
    val state = f.state.copy(h = Heap(Seq(ofVariable, ofTarget, ofTargetOfTarget)))

    assert(f.shown(ofVariable, state) == "x")
    assert(f.logger.formatTerm(f.value(1), state, noPcs) == "x")
    assert(f.shown(ofTarget, state) == "*x")
    assert(f.shown(ofTargetOfTarget, state) == "**x")
    // p points to a pointer
    val ofPointer = f.chunk(f.pointer, f.value(3))
    val pointedTo = f.chunk(f.value(3))
    assert(f.shown(pointedTo, f.state.copy(h = Heap(Seq(ofPointer, pointedTo)))) == "**p")
  }

  test("a field is selected from the struct that a pointer points to") {
    val f = new Fixture
    def field(base: Term): Term = App(DomainFun(Identifier("ShStructget0of2"), Seq(sorts.Ref), sorts.Ref), Seq(base))
    // p points to a pointer to a struct
    val ofPointer = f.chunk(f.pointer, f.value(1))
    val state = f.state.copy(h = Heap(Seq(ofPointer)))

    // the getter is the address of the field, and the chunk for it is the field
    assert(f.logger.formatTerm(field(f.pointer), state, noPcs) == "&p.#0")
    assert(f.shown(f.chunk(field(f.pointer)), state) == "p.#0")
    // a field of the variable whose address `x` has
    assert(f.logger.formatTerm(field(f.address), state, noPcs) == "&x.#0")
    assert(f.shown(f.chunk(field(f.address)), state) == "x.#0")
    // a selector binds tighter than a dereference
    assert(f.shown(f.chunk(field(f.value(1))), state) == "(*p).#0")
    // a field of a struct that is a field itself
    assert(f.logger.formatTerm(field(field(f.pointer)), state, noPcs) == "&p.#0.#0")
  }

  test("a function that stands for a variable is printed as the variable or as its address") {
    val f = new Fixture

    assert(f.logger.formatTerm(f.application(global), f.state, noPcs) == "&g")
    assert(f.shown(f.chunk(f.application(global))) == "g")
    assert(f.logger.formatTerm(f.application(constant), f.state, noPcs) == "c")
    assert(f.shown(f.chunk(f.application(constant))) == "*c")
    // a function of the source is called, and its result can be a pointer
    assert(f.logger.formatTerm(f.application(function), f.state, noPcs) == "f()")
    assert(f.shown(f.chunk(f.application(function))) == "*f()")
  }

  test("a function that stands for a variable without a name in the source is not printed as a call") {
    val f = new Fixture
    val variable = f.application(unnamed)

    // marked as something that the source cannot write, so a path condition about it is not shown
    assert(f.logger.formatTerm(variable, f.state, noPcs) == s"🦁$variable🦁")
    assert(f.logger.formatTerm(BuiltinEquals(variable, Null), f.state, noPcs).contains(s"🦁$variable🦁"))
  }

  test("a chunk of a field that does not hold the target of a pointer is printed by its encoding") {
    val f = new Fixture

    assert(f.shown(f.chunk(f.pointer, field = contents)) == s"{${f.pointer}}#contents")
    assert(f.shown(f.chunk(f.address, field = contents)) == s"{${f.address}}#contents")
  }

  test("a reference that only the encoding has is not printed as a pointer") {
    val f = new Fixture
    // e.g. the location of an element of an array
    val location = App(DomainFun(Identifier("ShArrayloc"), Seq(sorts.Ref, sorts.Int), sorts.Ref), Seq(f.pointer, IntLiteral(0)))

    assert(f.shown(f.chunk(location)) == s"{$location}#cell")
  }

  test("a value that no chunk ever held has no target that is printed") {
    val f = new Fixture

    assert(f.shown(f.chunk(f.value(1))) == s"{${f.value(1)}}#cell")
  }

  test("without a front end that reports pointer targets, chunks are printed by their encoding") {
    SymbExLogger.isPointerTarget = None
    val f = new Fixture

    assert(f.shown(f.chunk(f.pointer)) == s"{${f.pointer}}#cell")
    assert(f.shown(f.chunk(f.address)) == s"{${f.address}}#cell")
  }

  test("without a front end that reports the roles of variables, every variable is printed as its value") {
    SymbExLogger.variableRole = None
    val f = new Fixture

    assert(f.logger.formatTerm(f.address, f.state, noPcs) == "x")
    assert(f.shown(f.chunk(f.address)) == "*x")
    assert(f.logger.formatTerm(f.application(global), f.state, noPcs) == "g()")
  }

  test("path conditions about the address of a variable are shown, although the variable is never assigned") {
    val f = new Fixture
    // the executor ignores what a variable has when it is declared
    f.logger.ignoreTerm(f.pointer)
    f.logger.ignoreTerm(f.address)

    assert(!f.logger.isPCVisible(Not(BuiltinEquals(f.pointer, Null)), f.state, noPcs))
    assert(f.logger.isPCVisible(Not(BuiltinEquals(f.address, Null)), f.state, noPcs))
  }

  test("path conditions about the predicate instances of termination measures are not shown") {
    val f = new Fixture
    // `decreases lsegPred(p, nil)`: the termination plugin stores the measure's instance in a variable of the
    // encoding and relates the instances of recursive calls to it
    val instanceSort = sorts.UserSort(Identifier("PredicateInstance"))
    val measure = Var(Identifier("lsegPred_F__2145619781", "@", "1"), instanceSort, false)
    val instance = App(DomainFun(Identifier("PI_lsegPred_F"), Seq(sorts.Ref, sorts.Ref), instanceSort), Seq(f.pointer, Null))
    val nested = App(DomainFun(Identifier("nestedPredicates"), Seq(instanceSort, instanceSort), sorts.Bool), Seq(instance, measure))

    assert(!f.logger.isPCVisible(BuiltinEquals(measure, instance), f.state, noPcs))
    assert(!f.logger.isPCVisible(nested, f.state, noPcs))
    assert(!f.logger.isPCVisible(Not(nested), f.state, noPcs))
    assert(f.logger.isPCVisible(Not(BuiltinEquals(f.pointer, Null)), f.state, noPcs))
  }

  test("path conditions that apply the precondition function of a function are not shown, also in a quantifier") {
    val f = new Fixture
    // `forall k int :: k >= 0 ==> weight(k) >= 0`: next to the quantifier of the source, Silicon assumes one that
    // states the precondition of `weight` for `k`
    val k = Var(Identifier("k", "@", "1"), sorts.Int, false)
    val (sortsOfArguments, arguments) = (Seq(sorts.Snap, sorts.Int), Seq(viper.silicon.state.terms.Unit, k))
    val precondition = App(HeapDepFun(Identifier("weight%precondition"), sortsOfArguments, sorts.Bool), arguments)
    val weight = App(HeapDepFun(Identifier("weight"), sortsOfArguments, sorts.Int), arguments)
    val inRange = AtLeast(k, IntLiteral(0))
    def forall(body: Term) = Quantification(Forall, Seq(k), body, Seq())

    assert(!f.logger.isPCVisible(precondition, f.state, noPcs))
    assert(!f.logger.isPCVisible(forall(precondition), f.state, noPcs))
    assert(!f.logger.isPCVisible(forall(Implies(inRange, And(inRange, precondition))), f.state, noPcs))
    assert(f.logger.isPCVisible(forall(Implies(inRange, AtLeast(weight, IntLiteral(0)))), f.state, noPcs))
  }

  test("path conditions about what a source variable has when it is declared are not shown") {
    val f = new Fixture
    val statement = ast.Assert(ast.TrueLit()())()
    def isNull(value: Term): Term = BuiltinEquals(value, Null)
    // The encoding declares the variable with a value and then assigns to it. The executor records the chunks
    // after each statement.
    val declared = f.state.copy(h = Heap(Seq(f.chunk(f.address, f.value(1)), f.chunk(f.pointer, f.value(3)))))
    f.logger.populateSnaps(declared, statement)
    val assigned = f.state.copy(h = Heap(Seq(f.chunk(f.address, f.value(2)), f.chunk(f.pointer, f.value(3)))))
    f.logger.populateSnaps(assigned, statement)

    assert(!f.logger.isPCVisible(isNull(f.value(1)), assigned, noPcs))
    assert(f.logger.isPCVisible(isNull(f.value(2)), assigned, noPcs))
    // the first value of the target of a pointer is an ordinary value
    assert(f.logger.isPCVisible(isNull(f.value(3)), assigned, noPcs))
  }

  /** The address of the first field of the struct at `struct`, as Gobra encodes it. */
  private def fieldAddress(struct: Term): Term =
    App(DomainFun(Identifier("ShStructget0of2[Ref]"), Seq(sorts.Ref), sorts.Ref), Seq(struct))

  test("path conditions about what the fields of a struct variable have when it is declared are not shown") {
    val f = new Fixture
    val statement = ast.Assert(ast.TrueLit()())()
    def isNull(value: Term): Term = BuiltinEquals(value, Null)
    // The encoding reaches the fields of the struct through copies of its address: `fn$$0 := x` to declare the
    // variable and `fn$$1 := x` to assign to it. The executor records the chunks after each statement, with the
    // path conditions, which define the copies.
    val first = Var(Identifier("fn$$0", "@", "5"), sorts.Ref, false)
    val second = Var(Identifier("fn$$1", "@", "6"), sorts.Ref, false)
    val pcs = InsertionOrderedSet[Term](Seq(BuiltinEquals(first, f.address), BuiltinEquals(second, f.address)))
    val declared = f.state.copy(h = Heap(Seq(f.chunk(fieldAddress(first), f.value(1)))))
    f.logger.populateSnaps(declared, statement, pcs)
    val assigned = f.state.copy(h = Heap(Seq(f.chunk(fieldAddress(second), f.value(2)))))
    f.logger.populateSnaps(assigned, statement, pcs)

    assert(!f.logger.isPCVisible(isNull(f.value(1)), assigned, pcs))
    assert(f.logger.isPCVisible(isNull(f.value(2)), assigned, pcs))
  }

  test("what a struct has that the encoding allocates for a temporary is an ordinary value") {
    val f = new Fixture
    val statement = ast.Assert(ast.TrueLit()())()
    // `new` allocates a struct for a temporary, and nothing assigns its fields again. A temporary in the body of a
    // predicate can have the same name and the address of a struct: it is registered when the predicate is unfolded.
    val allocated = Var(Identifier("fn$$0", "@", "5"), sorts.Ref, false)
    f.logger.registerVariable(x, "fn$$0")
    val state = f.state.copy(h = Heap(Seq(f.chunk(fieldAddress(allocated), f.value(1)), f.chunk(allocated, f.value(2)))))
    f.logger.populateSnaps(state, statement)

    assert(f.logger.isPCVisible(BuiltinEquals(f.value(1), Null), state, noPcs))
    assert(f.logger.isPCVisible(BuiltinEquals(f.value(2), Null), state, noPcs))
  }

  // If the program has a quantified permission to a field, e.g. for the elements of an array, Silicon has all chunks
  // of the field with the values in a function: one for a variable alone, too.

  /** A function with the values of the field `cell`. */
  private def valueMap(name: String): Term =
    Var(Identifier(name, "@", "1"), sorts.FieldValueFunction(sorts.Ref, cell.name), false)

  /** The chunk of the quantified field `cell` for `receiver` alone, with the values in `valueMap`. */
  private def single(valueMap: Term, receiver: Term): QuantifiedFieldChunk =
    QuantifiedFieldChunk(BasicChunkIdentifier(cell.name), valueMap, BuiltinEquals(`?r`, receiver), None, FullPerm, None,
      None, Some(receiver), None)

  /** That `cell` is null at `receiver`, as Silicon reads it from `valueMap`. */
  private def isNullAt(valueMap: Term, receiver: Term): Term = BuiltinEquals(Lookup(cell.name, valueMap, receiver), Null)

  test("path conditions about what a source variable has when it is declared are not shown if its field is quantified") {
    val f = new Fixture
    val statement = ast.Assert(ast.TrueLit()())()
    // The encoding declares the variable with a value and then assigns to it. Silicon reads a field that has
    // several chunks from a summary of them.
    val target = single(valueMap("sm0"), f.pointer)
    val declared = single(valueMap("sm1"), f.address)
    val assigned = single(valueMap("sm2"), f.address)
    val (summary, later) = (valueMap("sm3"), valueMap("sm4"))
    f.logger.recordSummary(summary, cell, Seq(target, declared))
    f.logger.populateSnaps(f.state.copy(h = Heap(Seq(target, declared))), statement)
    f.logger.recordSummary(later, cell, Seq(target, assigned))
    val state = f.state.copy(h = Heap(Seq(target, assigned)))
    f.logger.populateSnaps(state, statement)

    assert(!f.logger.isPCVisible(isNullAt(declared.fvf, f.address), state, noPcs))
    assert(!f.logger.isPCVisible(isNullAt(summary, f.address), state, noPcs))
    assert(f.logger.isPCVisible(isNullAt(assigned.fvf, f.address), state, noPcs))
    assert(f.logger.isPCVisible(isNullAt(later, f.address), state, noPcs))
    // the first value of the target of a pointer is an ordinary value, also in a summary with the declared one
    assert(f.logger.isPCVisible(isNullAt(target.fvf, f.pointer), state, noPcs))
    assert(f.logger.isPCVisible(isNullAt(summary, f.pointer), state, noPcs))
  }

  test("path conditions about what a quantified field of a struct variable has when it is declared are not shown") {
    val f = new Fixture
    val statement = ast.Assert(ast.TrueLit()())()
    // as for a field that is not quantified, the encoding reaches the field through copies of the struct's address
    val first = Var(Identifier("fn$$0", "@", "5"), sorts.Ref, false)
    val second = Var(Identifier("fn$$1", "@", "6"), sorts.Ref, false)
    val pcs = InsertionOrderedSet[Term](Seq(BuiltinEquals(first, f.address), BuiltinEquals(second, f.address)))
    val declared = single(valueMap("sm1"), fieldAddress(first))
    f.logger.populateSnaps(f.state.copy(h = Heap(Seq(declared))), statement, pcs)
    val assigned = single(valueMap("sm2"), fieldAddress(second))
    val state = f.state.copy(h = Heap(Seq(assigned)))
    f.logger.populateSnaps(state, statement, pcs)

    assert(!f.logger.isPCVisible(isNullAt(declared.fvf, fieldAddress(first)), state, pcs))
    assert(f.logger.isPCVisible(isNullAt(assigned.fvf, fieldAddress(second)), state, pcs))
  }

  test("a bound of a permission amount that depends on the comparison of a location with itself is not shown") {
    val f = new Fixture
    // Silicon assumes the bounds of the permission of a chunk for a single location: the chunk has permission where
    // the location is the chunk's
    val location = fieldAddress(f.address)
    val amount = Ite(BuiltinEquals(location, location), FullPerm, NoPerm)
    assert(!f.logger.isPCVisible(PermAtMost(NoPerm, amount), f.state, noPcs))
    assert(!f.logger.isPCVisible(PermAtMost(amount, FullPerm), f.state, noPcs))
    // a bound of an amount that depends on something else
    val other = Ite(BuiltinEquals(location, f.pointer), FullPerm, NoPerm)
    assert(f.logger.isPCVisible(PermAtMost(NoPerm, other), f.state, noPcs))
    assert(f.logger.isPCVisible(PermLess(NoPerm, other), f.state, noPcs))
  }

  test("a temporary of the encoding with the address of a variable that is a function is printed as that address") {
    val f = new Fixture
    // `fn$$0 := g_G(); fn$$1 := ShStructget0of2(fn$$0)`: the encoding copies the address of a struct before it
    // accesses the fields, also that of a global variable and that of a field of it which is a struct
    val copy = Var(Identifier("fn$$0", "@", "5"), sorts.Ref, false)
    val inner = Var(Identifier("fn$$1", "@", "6"), sorts.Ref, false)
    val pcs = InsertionOrderedSet[Term](Seq(
      BuiltinEquals(copy, f.application(global)), BuiltinEquals(inner, fieldAddress(copy))))
    // The program applies the function of the field to the copy: that application has the name of the field.
    f.logger.functionApps.update(fieldAddress(copy),
      ast.DomainFuncApp("ShStructget0of2", Seq(x.localVar), scala.collection.immutable.Map.empty)(
        ast.NoPosition, ast.NoInfo, ast.Ref, "ShStruct", ast.NoTrafos))

    assert(f.logger.formatTerm(copy, f.state, pcs) == "&g")
    assert(f.logger.formatTerm(inner, f.state, pcs) == "&g.inner")
    assert(f.logger.formatChunks(Seq(f.chunk(fieldAddress(copy)), f.chunk(fieldAddress(inner))), f.state, pcs) ==
      Seq("acc(&g.inner)", "acc(&g.inner.#0)"))
    // a temporary with the result of a function of the source, or with the value of a variable, keeps its name
    val result = Var(Identifier("fn$$2", "@", "7"), sorts.Ref, false)
    val value = Var(Identifier("fn$$3", "@", "8"), sorts.Ref, false)
    val others = InsertionOrderedSet[Term](Seq(
      BuiltinEquals(result, f.application(function)), BuiltinEquals(value, f.application(constant))))
    assert(f.logger.formatTerm(result, f.state, others).contains("fn$$2"))
    assert(f.logger.formatTerm(value, f.state, others).contains("fn$$3"))
  }

  test("path conditions about what a variable that is a function has when it is declared are not shown") {
    def isNull(value: Term): Term = BuiltinEquals(value, Null)
    // The front end allocates the variable with a statement at the position of the function, which is where the
    // source declares the variable, and assigns it there. The executor records the chunks after each statement.
    val f = new Fixture
    val variable = f.application(global)
    val declared = f.state.copy(h = Heap(Seq(f.chunk(variable, f.value(1)))))
    f.logger.populateSnaps(declared, ast.Inhale(ast.TrueLit()())(pos = global.pos))
    val assigned = f.state.copy(h = Heap(Seq(f.chunk(variable, f.value(2)))))
    f.logger.populateSnaps(assigned, ast.Assert(ast.TrueLit()())(pos = global.pos))
    assert(!f.logger.isPCVisible(isNull(f.value(1)), assigned, noPcs))
    assert(f.logger.isPCVisible(isNull(f.value(2)), assigned, noPcs))

    // so for the fields of a variable that is a struct, which the encoding reaches through a copy of its address
    val struct = new Fixture
    val copy = Var(Identifier("fn$$0", "@", "5"), sorts.Ref, false)
    val pcs = InsertionOrderedSet[Term](Seq(BuiltinEquals(copy, struct.application(global))))
    val fields = struct.state.copy(h = Heap(Seq(struct.chunk(fieldAddress(copy), struct.value(1)))))
    struct.logger.populateSnaps(fields, ast.Inhale(ast.TrueLit()())(pos = global.pos), pcs)
    assert(!struct.logger.isPCVisible(isNull(struct.value(1)), fields, pcs))

    // A member that does not declare the variable gets it from a specification, with an ordinary value: the
    // statement after which it first holds the chunk is not at the position of the function.
    val other = new Fixture
    val held = other.state.copy(h = Heap(Seq(other.chunk(other.application(global), other.value(1)))))
    other.logger.populateSnaps(held, ast.Assert(ast.TrueLit()())(pos = at(7, 2)))
    assert(other.logger.isPCVisible(isNull(other.value(1)), held, noPcs))
  }

  /** A statement at `line` and `column` of the source. */
  private def at(line: Int, column: Int): ast.Position =
    ast.TranslatedPosition(ast.SourcePosition(Paths.get("example.gobra"), line, column))

  test("a parameter that is copied into a variable in the heap is printed as what the variable held after the copy") {
    val f = new Fixture(ast.Method("test", Seq(ofMember), Nil, Nil, Nil, None)())
    f.logger.openMemberScope()
    // The encoding declares the variable in the heap with a value, and then copies the parameter into it, with the
    // position of the parameter: `x.cell := x_V0`. The executor records the chunks after each statement.
    val copied = ast.FieldAssign(ast.FieldAccess(x.localVar, cell)(), ofMember.localVar)(pos = at(3, 9))
    val parameter = Var(Identifier(ofMember.name, "@", "1"), sorts.Ref, false)
    val store = f.state.g + (ofMember.localVar -> ((parameter, None)))
    def stateWhereVariableHolds(value: Term): State = f.state.copy(g = store, h = Heap(Seq(f.chunk(f.address, value))))
    f.logger.populateSnaps(stateWhereVariableHolds(f.value(1)), ast.Assert(ast.TrueLit()())(pos = at(3, 9)))
    val afterCopy = stateWhereVariableHolds(f.value(2))
    f.logger.populateSnaps(afterCopy, copied)
    // the assignment defines what the variable holds
    val pcs = InsertionOrderedSet[Term](Seq(BuiltinEquals(f.value(2), parameter)))

    assert(f.logger.formatTerm(parameter, afterCopy, pcs) == "x")
    // the parameter is a pointer: the permission to its target
    assert(f.logger.formatChunks(Seq(f.chunk(parameter)), afterCopy, pcs) == Seq("acc(x)"))
    assert(!f.logger.isPCVisible(BuiltinEquals(f.value(2), parameter), afterCopy, pcs))
    // After the source has assigned the variable, the parameter is the value that the variable held before.
    val afterAssignment = stateWhereVariableHolds(f.value(3))
    f.logger.populateSnaps(afterAssignment, ast.Assert(ast.TrueLit()())(pos = at(5, 2)))
    assert(f.logger.formatTerm(parameter, afterAssignment, pcs) == "x_3_9")
    assert(f.logger.formatChunks(Seq(f.chunk(parameter)), afterAssignment, pcs) == Seq("acc(x_3_9)"))
    assert(f.logger.formatTerm(f.value(3), afterAssignment, pcs) == "x")
    assert(f.logger.auxiliaryAssigns(3).toSeq == Seq("x_3_9 = x"))
    // before the copy, the parameter is printed by its name
    assert(f.logger.formatTerm(parameter, afterAssignment, noPcs) == "x")
  }

  test("an assignment of a variable in the heap to itself does not make its value an earlier one") {
    val f = new Fixture
    f.logger.openMemberScope()
    def stateWith(chunk: BasicChunk): State = f.state.copy(h = Heap(Seq(chunk)))
    // `x.cell := x.cell`, e.g. Gobra's encoding of `return x` for a result with a name that is in the heap
    val toItself = ast.FieldAssign(ast.FieldAccess(x.localVar, cell)(), ast.FieldAccess(x.localVar, cell)())(pos = at(7, 2))
    // The variable is declared, and then assigned through the pointer `p`, which points to it: the chunk that
    // holds its value has the pointer as its receiver.
    f.logger.populateSnaps(stateWith(f.chunk(f.address, f.value(1))), ast.Assert(ast.TrueLit()())(pos = at(5, 2)))
    f.logger.populateSnaps(stateWith(f.chunk(f.pointer, f.value(2))), ast.Assert(ast.TrueLit()())(pos = at(6, 2)))
    // The assignment reads the value and writes it again: the executor makes up a value for it, which a path
    // condition defines as the value that was read.
    val afterIt = stateWith(f.chunk(f.address, f.value(3)))
    val conditions = InsertionOrderedSet[Term](Seq(BuiltinEquals(f.value(3), f.value(2))))
    f.logger.populateSnaps(afterIt, toItself)
    f.logger.closeScope(f.logger.openScope(new AfterExecuteRecord(toItself, afterIt, null) {
      override val pcs: InsertionOrderedSet[Term] = conditions
    }))

    // the variable holds the value that it held: nothing is said about an earlier value
    assert(f.logger.formatTerm(f.value(2), afterIt, conditions) == "x")
    assert(f.logger.formatTerm(f.value(3), afterIt, conditions) == "x")
    assert(!f.logger.isPCVisible(BuiltinEquals(f.value(3), f.value(2)), afterIt, conditions))
    assert(f.logger.formatPCs(noPcs, conditions, afterIt).isEmpty)
    assert(f.logger.auxiliaryAssigns.isEmpty)
    // in a state before the assignment, the value is what the target of the pointer holds
    assert(f.logger.formatTerm(f.value(2), stateWith(f.chunk(f.pointer, f.value(2))), noPcs) == "*p")
  }

  test("what a variable in the heap holds when it is declared is shown if the source assigns it in place of a result") {
    // where the body returns, the result is assigned from the variable: `x_V0 := x.cell`
    val returned = ast.LocalVarAssign(ofMember.localVar, ast.FieldAccess(x.localVar, cell)())()
    val f = new Fixture(ast.Method("test", Nil, Seq(ofMember), Nil, Nil, Some(ast.Seqn(Seq(returned), Seq(x))()))())
    f.logger.openMemberScope()
    val declared = f.state.copy(h = Heap(Seq(f.chunk(f.address, f.value(1)))))
    f.logger.populateSnaps(declared, ast.Assert(ast.TrueLit()())())

    // e.g. the zero value of a named result: the result has it in the source until it is assigned
    assert(f.logger.isPCVisible(BuiltinEquals(f.value(1), Null), declared, noPcs))
    assert(f.logger.formatTerm(BuiltinEquals(f.value(1), Null), declared, noPcs) == "(x == null)")
  }
}

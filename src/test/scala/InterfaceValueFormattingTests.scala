// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

package viper.silicon.tests

import org.scalatest.Outcome
import org.scalatest.funsuite.AnyFunSuite
import viper.silicon.{Config, Map}
import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.logger.{DomainFunctionRole, FunctionRole, LogConfig, MemberSymbExLog, SymbExLog, SymbExLogger}
import viper.silicon.state.{DefaultSymbolConverter, Identifier, State, Store}
import viper.silicon.state.terms.{App, BuiltinEquals, DomainFun, Not, Null, SeqSingleton, Term, Unit, Var, sorts}
import viper.silicon.verifier.Verifier
import viper.silver.ast

/** How the logger prints Gobra's encoding of a value of the source in a value of an interface type: the pair of
  * the value, in a box, and its type. The source converts the value where an interface type is expected, so the
  * pair is printed as the value. Types, the dynamic type of an interface value and type assertions are printed in
  * Gobra's syntax if the front end tells their functions apart. */
class InterfaceValueFormattingTests extends AnyFunSuite {
  override protected def withFixture(test: NoArgTest): Outcome = SymbExLogger.synchronized {
    val previousConfig = Verifier.config
    val previousFinder = SymbExLogger.sourceNameFinder
    val previousDomainFunctionRole = SymbExLogger.domainFunctionRole
    val previousFunctionRole = SymbExLogger.functionRole
    val previousLoggers = SymbExLogger.loggers.keySet.toSet
    Verifier.config = new Config(Seq())
    SymbExLogger.sourceNameFinder = None
    // Only the program of the types fixture declares the functions that have roles.
    SymbExLogger.domainFunctionRole = Some((declaration, _) => domainRoles.get(declaration.name))
    SymbExLogger.functionRole = Some(declaration => functionRoles.get(declaration.name))
    try super.withFixture(test)
    finally {
      SymbExLogger.sourceNameFinder = previousFinder
      SymbExLogger.domainFunctionRole = previousDomainFunctionRole
      SymbExLogger.functionRole = previousFunctionRole
      SymbExLogger.loggers.keys.filterNot(previousLoggers.contains).toList.foreach { logger =>
        SymbExLogger.loggers.remove(logger)
      }
      Verifier.config = previousConfig
    }
  }

  // The fixture's state comes without path conditions.
  private val noPcs = InsertionOrderedSet.empty[Term]

  // Gobra's encoding of types (TypeComponentImpl), without its axioms: a function of the domain `Types` for each
  // type head, applied to the types that the type is built from.
  private val typesType = ast.DomainType("Types", scala.collection.immutable.Map.empty)(Seq.empty)
  private def typeFunction(head: String, arity: Int) =
    ast.DomainFunc(s"${head}_Types", (0 until arity).map(i => ast.LocalVarDecl(s"t$i", typesType)()), typesType)(
      domainName = "Types")

  private val pointerType = typeFunction("pointer", 1)
  private val mapType = typeFunction("map", 2)
  private val intType = typeFunction("int", 0)
  private val cellType = typeFunction("Cell_deadbeef_T", 0)
  private val stringerType = typeFunction("Stringer_deadbeef_T", 0)
  /** `struct{x int}`, which has no syntax in the log. */
  private val structType = typeFunction("struct_xA", 1)
  private val subtype = ast.DomainFunc("behavioral_subtype_Types",
    Seq(ast.LocalVarDecl("l", typesType)(), ast.LocalVarDecl("r", typesType)()), ast.Bool)(domainName = "Types")

  // A type assertion returns its second argument once it has asserted the first (ConditionsImpl). The fixture's
  // values of interface types are references, so one function returns both what they hold and themselves.
  private val assertion = ast.Function("assertArg2_Ref",
    Seq(ast.LocalVarDecl("b", ast.Bool)(), ast.LocalVarDecl("y", ast.Ref)()), ast.Ref, Nil, Nil, None)()
  // the dynamic type of a value of the interface type `Stringer` (InterfaceEncoding)
  private val typeOfStringer = ast.Function("typeOfInterface_Stringer_deadbeef_T",
    Seq(ast.LocalVarDecl("itf", ast.Ref)()), typesType, Nil, Nil, None)()

  private val domainRoles = Map[String, DomainFunctionRole](
    pointerType.name -> DomainFunctionRole.Type(Seq("*", "")),
    mapType.name -> DomainFunctionRole.Type(Seq("map[", "]", "")),
    intType.name -> DomainFunctionRole.Type(Seq("int")),
    cellType.name -> DomainFunctionRole.Type(Seq("Cell")),
    stringerType.name -> DomainFunctionRole.Type(Seq("Stringer")),
    subtype.name -> DomainFunctionRole.Subtype)

  private val functionRoles = Map[String, FunctionRole](
    assertion.name -> FunctionRole.Asserted,
    typeOfStringer.name -> FunctionRole.DynamicType)

  private val typesProgram = ast.Program(
    Seq(ast.Domain("Types", Seq(pointerType, mapType, intType, cellType, stringerType, structType, subtype), Nil)()),
    Nil, Seq(assertion, typeOfStringer), Nil, Nil, Nil)()

  private val converter = new DefaultSymbolConverter

  // Silicon's symbols for the domain functions carry their result sort, e.g. `pointer_Types[Types]`.
  private def typeApp(function: ast.DomainFunc, args: Term*): Term = App(converter.toFunction(function, typesProgram), args)
  // A function of the Viper program is applied to the snapshot of its precondition first.
  private def call(function: ast.Function, args: Term*): Term = App(converter.toFunction(function), Unit +: args)

  private class Fixture(program: ast.Program = ast.Program(Nil, Nil, Nil, Nil, Nil, Nil)()) {
    private def variable(name: String): (ast.AbstractLocalVar, (Term, Option[ast.Exp])) =
      ast.LocalVar(name, ast.Ref)() -> ((Var(Identifier(name, "@", "0"), sorts.Ref, false), None))
    private val variables = Seq("c", "d", "i").map(variable)
    /** Two values of the source, and a value of an interface type. */
    val Seq(c, d, i) = variables.map(_._2._1)
    val state = State(
      g = Store(variables),
      program = program,
      currentMember = None,
      currentBlock = None,
      predicateData = Map.empty,
      functionData = Map.empty)
    private val config = LogConfig.default()
    private val member = ast.Method("test", Nil, Nil, Nil, Nil, None)()
    // Formatting does not inspect the member's path-condition stack.
    val logger = new MemberSymbExLog(SymbExLog(config), config, member, null)

    // encoded types, values of the domain `Types`
    private val types = sorts.UserSort(Identifier("Types"))
    private def apply(name: String, result: viper.silicon.state.terms.Sort, arguments: Term*): Term =
      App(DomainFun(Identifier(name), arguments.map(_.sort), result), arguments)

    def typeOf(name: String): Term = apply(name + "_deadbeef_T_Types[Types]", types)
    /** The type of nil of an interface type. */
    val nilType: Term = apply("nil_Types[Types]", types)
    def box(value: Term): Term = apply("box_Poly[Ref]", sorts.Ref, value)
    def unbox(boxed: Term): Term = apply("unbox_Poly[Ref]", sorts.Ref, boxed)
    def pair(first: Term, second: Term): Term = apply("tuple2[Tuple2[Ref, Types]]", sorts.Ref, first, second)
    def first(pair: Term): Term = apply("get0of2[Ref]", sorts.Ref, pair)
    def second(pair: Term): Term = apply("get1of2[Types]", types, pair)
    def fieldOf(struct: Term): Term = apply("ShStructget0of1", sorts.Ref, struct)
    def owns(arguments: Term*): Term = apply("owns", sorts.Bool, arguments: _*)

    /** `value` in a value of an interface type. */
    def inInterface(value: Term, typeName: String = "Cell"): Term = pair(box(value), typeOf(typeName))

    def shown(term: Term): String = logger.formatTerm(term, state, noPcs)
  }

  test("a value in a value of an interface type is printed as the value") {
    val f = new Fixture

    assert(f.shown(f.inInterface(f.c)) == "c")
    // as an argument, as an element, and compared with a value of the interface type
    assert(f.shown(f.owns(f.inInterface(f.c), f.inInterface(f.d, "Node"))) == "owns(c, d)")
    assert(f.shown(SeqSingleton(f.inInterface(f.c))) == "seq[Ref]{c}")
    assert(f.shown(BuiltinEquals(f.i, f.inInterface(f.c))) == "(i == c)")
    assert(f.shown(Not(BuiltinEquals(f.inInterface(f.c), f.i))) == "(c != i)")
  }

  test("what such an interface value holds is the value") {
    val f = new Fixture
    val held = f.unbox(f.first(f.inInterface(f.c)))

    assert(f.shown(held) == "c")
    // e.g. a field of the receiver in the body of a predicate that implements a predicate of an interface
    assert(f.shown(f.fieldOf(held)) == "&c.#0")
  }

  test("the parts of such an interface value are printed by their encoding") {
    val f = new Fixture

    assert(f.shown(f.first(f.inInterface(f.c))) == "box_Poly[Ref](c)")
    assert(f.shown(f.second(f.inInterface(f.c))) == "Cell_deadbeef_T_Types[Types]()")
  }

  test("interface values that hold values of different types keep their encoding when they are compared") {
    val f = new Fixture
    val cell = f.inInterface(f.c)
    val node = f.inInterface(f.d, "Node")
    val encodedCell = "tuple2[Tuple2[Ref, Types]](box_Poly[Ref](c), Cell_deadbeef_T_Types[Types]())"
    val encodedNode = "tuple2[Tuple2[Ref, Types]](box_Poly[Ref](d), Node_deadbeef_T_Types[Types]())"

    // They are different, also if the values are printed alike: the types show it.
    assert(f.shown(BuiltinEquals(cell, node)) == s"($encodedCell == $encodedNode)")
    assert(f.shown(Not(BuiltinEquals(cell, node))) == s"($encodedCell != $encodedNode)")
    // values of one type are compared as the values
    assert(f.shown(BuiltinEquals(cell, f.inInterface(f.d))) == "(c == d)")
  }

  test("nil of an interface type is printed as nil") {
    val f = new Fixture
    val nilValue = f.pair(Null, f.nilType)

    assert(f.shown(nilValue) == "nil")
    assert(f.shown(Not(BuiltinEquals(f.i, nilValue))) == "(i != nil)")
    // an interface value that holds a value is not nil
    assert(f.shown(Not(BuiltinEquals(f.inInterface(f.c), nilValue))) == "(c != nil)")
  }

  test("other pairs and the contents of other interface values keep their encoding") {
    val f = new Fixture

    // a pair that does not hold a value in a box
    assert(f.shown(f.pair(f.c, f.typeOf("Cell"))) == "tuple2[Tuple2[Ref, Types]](c, Cell_deadbeef_T_Types[Types]())")
    // what a value of an interface type holds that is not built from a value: a type assertion
    assert(f.shown(f.unbox(f.first(f.i))) == "unbox_Poly[Ref](get0of2[Ref](i))")
  }

  test("a type is written as a type expression") {
    val f = new Fixture(typesProgram)
    val cellPointer = typeApp(pointerType, typeApp(cellType))

    assert(f.shown(cellPointer) == "type[*Cell]")
    assert(f.shown(typeApp(mapType, typeApp(intType), cellPointer)) == "type[map[int]*Cell]")
    // the dynamic type of a value of an interface type, and the type of the value that such a value holds
    assert(f.shown(BuiltinEquals(f.second(f.i), cellPointer)) == "(typeOf(i) == type[*Cell])")
    assert(f.shown(f.second(f.pair(f.box(f.c), cellPointer))) == "type[*Cell]")
    assert(f.shown(call(typeOfStringer, f.i)) == "typeOf(i)")
  }

  test("a type that is built from a type without syntax keeps its encoding") {
    val f = new Fixture(typesProgram)

    // Only the types that it is built from and that have syntax are written as type expressions: it is not source
    // code, and the path conditions that mention it are left out.
    assert(f.shown(typeApp(pointerType, typeApp(structType, typeApp(intType)))) ==
      "pointer_Types[Types](struct_xA_Types[Types](type[int]))")
  }

  test("a type assertion is written as in the source") {
    val f = new Fixture(typesProgram)
    val cellPointer = typeApp(pointerType, typeApp(cellType))
    val toCell = call(assertion, typeApp(subtype, f.second(f.i), cellPointer), f.unbox(f.first(f.i)))

    assert(f.shown(toCell) == "i.(*Cell)")
    assert(f.shown(f.fieldOf(toCell)) == "&i.(*Cell).#0")
    // to an interface type: the value itself
    assert(f.shown(call(assertion, typeApp(subtype, f.second(f.i), typeApp(stringerType)), f.i)) == "i.(Stringer)")
    // the dynamic type of a value of a non-empty interface type is taken with a function
    assert(f.shown(call(assertion, typeApp(subtype, call(typeOfStringer, f.i), cellPointer), f.unbox(f.first(f.i)))) ==
      "i.(*Cell)")
  }

  test("a type assertion of a value that the source converts to an interface type is the value") {
    val f = new Fixture(typesProgram)
    val cellPointer = typeApp(pointerType, typeApp(cellType))
    // e.g. the argument `c` of a predicate whose parameter has an interface type, and in whose body it is asserted
    val converted = f.pair(f.box(f.c), cellPointer)

    assert(f.shown(call(assertion, typeApp(subtype, f.second(converted), cellPointer), f.unbox(f.first(converted)))) ==
      "c")
    assert(f.shown(call(assertion, typeApp(subtype, f.second(converted), typeApp(stringerType)), converted)) == "c")
  }

  test("other assertions are written as the value") {
    val f = new Fixture(typesProgram)
    val structPointer = typeApp(pointerType, typeApp(structType, typeApp(intType)))

    // the condition is not a type assertion
    assert(f.shown(call(assertion, BuiltinEquals(f.c, f.d), f.c)) == "c")
    // the value is not the asserted interface value, nor what it holds
    assert(f.shown(call(assertion, typeApp(subtype, f.second(f.i), typeApp(stringerType)), f.c)) == "c")
    // the asserted type has no syntax
    assert(f.shown(call(assertion, typeApp(subtype, f.second(f.i), structPointer), f.unbox(f.first(f.i)))) ==
      "unbox_Poly[Ref](get0of2[Ref](i))")
  }
}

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
import viper.silicon.logger.{LogConfig, MemberSymbExLog, SymbExLog, SymbExLogger}
import viper.silicon.state.{Identifier, State, Store}
import viper.silicon.state.terms.{App, BuiltinEquals, DomainFun, Not, Null, SeqSingleton, Term, Var, sorts}
import viper.silicon.verifier.Verifier
import viper.silver.ast

/** How the logger prints Gobra's encoding of a value of the source in a value of an interface type: the pair of
  * the value, in a box, and its type. The source converts the value where an interface type is expected, so the
  * pair is printed as the value. */
class InterfaceValueFormattingTests extends AnyFunSuite {
  override protected def withFixture(test: NoArgTest): Outcome = SymbExLogger.synchronized {
    val previousConfig = Verifier.config
    val previousFinder = SymbExLogger.sourceNameFinder
    val previousLoggers = SymbExLogger.loggers.keySet.toSet
    Verifier.config = new Config(Seq())
    SymbExLogger.sourceNameFinder = None
    try super.withFixture(test)
    finally {
      SymbExLogger.sourceNameFinder = previousFinder
      SymbExLogger.loggers.keys.filterNot(previousLoggers.contains).toList.foreach { logger =>
        SymbExLogger.loggers.remove(logger)
      }
      Verifier.config = previousConfig
    }
  }

  // The fixture's state comes without path conditions.
  private val noPcs = InsertionOrderedSet.empty[Term]

  private class Fixture {
    private def variable(name: String): (ast.AbstractLocalVar, (Term, Option[ast.Exp])) =
      ast.LocalVar(name, ast.Ref)() -> ((Var(Identifier(name, "@", "0"), sorts.Ref, false), None))
    private val variables = Seq("c", "d", "i").map(variable)
    /** Two values of the source, and a value of an interface type. */
    val Seq(c, d, i) = variables.map(_._2._1)
    val state = State(
      g = Store(variables),
      program = ast.Program(Nil, Nil, Nil, Nil, Nil, Nil)(),
      currentMember = None,
      currentBlock = None,
      predicateData = Map.empty,
      functionData = Map.empty)
    private val config = LogConfig.default()
    private val member = ast.Method("test", Nil, Nil, Nil, Nil, None)()
    // Formatting does not inspect the member's path-condition stack.
    val logger = new MemberSymbExLog(SymbExLog(config), config, member, null)

    // The sort of the encoded types does not matter here.
    private val types = sorts.Int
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
    assert(f.shown(SeqSingleton(f.inInterface(f.c))) == "[c]")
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
}

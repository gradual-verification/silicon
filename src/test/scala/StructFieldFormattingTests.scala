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
import viper.silicon.resources.FieldID
import viper.silicon.state.{BasicChunk, BasicChunkIdentifier, Heap, Identifier, State, Store}
import viper.silicon.state.terms.{App, BuiltinEquals, DomainFun, FullPerm, IntLiteral, Sort, Term, Var, sorts}
import viper.silicon.verifier.Verifier
import viper.silver.ast

class StructFieldFormattingTests extends AnyFunSuite {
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
    val local = ast.LocalVar("value", ast.Ref)()
    val receiver = Var(Identifier("value", "@", "0"), sorts.Ref, false)
    val state = State(
      g = Store(local -> (receiver, None)),
      program = ast.Program(Nil, Nil, Nil, Nil, Nil, Nil)(),
      currentMember = None,
      currentBlock = None,
      predicateData = Map.empty,
      functionData = Map.empty)
    private val config = LogConfig.default()
    private val member = ast.Method("test", Nil, Nil, Nil, Nil, None)()
    // Formatting does not inspect the member's path-condition stack.
    val logger = new MemberSymbExLog(SymbExLog(config), config, member, null)

    def getter(name: String, base: Term = receiver): Term =
      App(DomainFun(Identifier(name), Seq(sorts.Ref), sorts.Ref), Seq(base))

    def source(name: String, base: ast.Exp = local): ast.DomainFuncApp =
      ast.DomainFuncApp(name, Seq(base), scala.collection.immutable.Map.empty)(
        ast.NoPosition, ast.NoInfo, ast.Ref, "ShStruct", ast.NoTrafos)

    def chunk(receiver: Term, snapshot: Term = IntLiteral(0)): BasicChunk =
      BasicChunk(FieldID, BasicChunkIdentifier("valueField"), Seq(receiver), None,
        snapshot, None, FullPerm, None)
  }

  test("shared struct getters use field names from the recorded source node") {
    val f = new Fixture
    val getter = f.getter("ShStructget0of3")
    val source = f.source("ShStructget0of3")
    f.logger.functionApps.update(getter, source)
    SymbExLogger.sourceNameFinder = Some(node => if (node eq source) Some("first") else None)

    // the getter is the address of the field, and the chunk for it is the field
    assert(f.logger.formatTerm(getter, f.state, noPcs) == "&value.first")
    assert(f.logger.formatBasicChunk(f.chunk(getter), f.state, noPcs) == "value.first")
  }

  test("nested shared struct getters resolve each field from its own source node") {
    val f = new Fixture
    val outer = f.getter("ShStructget0of3[Ref]")
    val inner = f.getter("ShStructget1of2[Ref]", outer)
    val outerSource = f.source("ShStructget0of3")
    val innerSource = f.source("ShStructget1of2", outerSource)
    f.logger.functionApps.update(outer, outerSource)
    f.logger.functionApps.update(inner, innerSource)
    val names = Map[ast.Node, String](outerSource -> "nested", innerSource -> "leaf")
    SymbExLogger.sourceNameFinder = Some(names.get)

    assert(f.logger.formatTerm(inner, f.state, noPcs) == "&value.nested.leaf")
    assert(f.logger.formatBasicChunk(f.chunk(inner), f.state, noPcs) == "value.nested.leaf")
  }

  test("shared struct getters fall back to the index without a field-name callback") {
    val f = new Fixture
    val getter = f.getter("ShStructget1of3")
    f.logger.functionApps.update(getter, f.source("ShStructget1of3"))

    assert(f.logger.formatTerm(getter, f.state, noPcs) == "&value.#1")
    assert(f.logger.formatBasicChunk(f.chunk(getter), f.state, noPcs) == "value.#1")
  }

  test("shared struct getters fall back to the index without a recorded source node") {
    val f = new Fixture
    val getter = f.getter("ShStructget2of3")
    SymbExLogger.sourceNameFinder = Some(_ => Some("unavailable"))

    assert(f.logger.formatTerm(getter, f.state, noPcs) == "&value.#2")
    assert(f.logger.formatBasicChunk(f.chunk(getter), f.state, noPcs) == "value.#2")
  }

  test("shared struct getters fall back to the index when the source has no field name") {
    val f = new Fixture
    val getter = f.getter("ShStructget0of3")
    f.logger.functionApps.update(getter, f.source("ShStructget0of3"))
    SymbExLogger.sourceNameFinder = Some(_ => None)

    assert(f.logger.formatTerm(getter, f.state, noPcs) == "&value.#0")
    assert(f.logger.formatBasicChunk(f.chunk(getter), f.state, noPcs) == "value.#0")
  }

  test("unrelated domain functions retain their ordinary term and chunk formatting") {
    val f = new Fixture
    val term = f.getter("OtherDomainFunction")
    f.logger.functionApps.update(term, f.source("OtherDomainFunction"))
    SymbExLogger.sourceNameFinder = Some(_ => Some("notAField"))

    assert(f.logger.formatTerm(term, f.state, noPcs) == "OtherDomainFunction(value)")
    assert(f.logger.formatBasicChunk(f.chunk(term), f.state, noPcs) == s"{$term}#valueField")
  }

  test("a temporary of the encoding equal to the value of a field in the heap is printed as that field") {
    val f = new Fixture
    val temporary = Var(Identifier("N4", "@", "0"), sorts.Int, false)
    val earlierVersion = Var(Identifier("x_V0", "@", "1"), sorts.Int, false)
    val fieldValue = Var(Identifier("$t", "@", "7"), sorts.Int, false)
    val state = f.state.copy(h = Heap(Seq(f.chunk(f.getter("ShStructget1of3"), fieldValue))))
    f.logger.populateSnaps(state, ast.Assert(ast.TrueLit()())())
    // `N4 := x` and `value.#1 = N4`, where x has been assigned again since: only the field still holds the value.
    val pcs = InsertionOrderedSet[Term](Seq(BuiltinEquals(temporary, earlierVersion), BuiltinEquals(fieldValue, temporary)))

    assert(f.logger.formatTerm(temporary, state, pcs) == "value.#1")
    // Once the field no longer holds that value either, the first equal variable is used.
    assert(f.logger.formatTerm(temporary, f.state, pcs) == "old(x_V0)")
  }

  test("a field of a struct value that is built from the values of its fields is printed as that value") {
    val f = new Fixture
    def tuple(fields: Term*): Term = {
      val sort = sorts.UserSort(Identifier(fields.map(_.sort).mkString("Tuple2[", ", ", "]")))
      App(DomainFun(Identifier(s"tuple2[$sort]"), fields.map(_.sort), sort), fields)
    }
    def field(index: Int, value: Term, sort: Sort = sorts.Int): Term =
      App(DomainFun(Identifier(s"get${index}of2[$sort]"), Seq(value.sort), sort), Seq(value))
    val pair = tuple(IntLiteral(7), IntLiteral(2))
    val nested = tuple(pair, IntLiteral(3))
    // `fn$$2 := tuple2(tuple2(7, 2), 3)`: the encoding assigns a struct value to a temporary, and then its fields
    // to the locations of the struct
    val temporary = Var(Identifier("fn$$2", "@", "3"), nested.sort, false)
    val pcs = InsertionOrderedSet[Term](Seq(BuiltinEquals(temporary, nested)))

    assert(f.logger.formatTerm(field(0, pair), f.state, noPcs) == "7")
    assert(f.logger.formatTerm(field(1, temporary), f.state, pcs) == "3")
    // a field of a field that is a struct
    val inner = field(0, temporary, pair.sort)
    assert(f.logger.formatTerm(field(1, inner), f.state, pcs) == "2")
    // the fields of a struct value that is not built from them keep their encoding
    assert(f.logger.formatTerm(field(1, temporary), f.state, noPcs).contains("get1of2"))
  }

  test("a temporary of the encoding that is the address of a field is printed as that address") {
    val f = new Fixture
    // `fn$$0 := value; fn$$1 := ShStructget0of2(fn$$0)`: the encoding copies the address of a field that is a
    // struct before it accesses the fields of that struct
    val copy = Var(Identifier("fn$$0", "@", "1"), sorts.Ref, false)
    val inner = Var(Identifier("fn$$1", "@", "2"), sorts.Ref, false)
    val pcs = InsertionOrderedSet[Term](Seq(
      BuiltinEquals(copy, f.receiver), BuiltinEquals(inner, f.getter("ShStructget0of2", copy))))

    assert(f.logger.formatTerm(inner, f.state, pcs) == "&value.#0")
    assert(f.logger.formatBasicChunk(f.chunk(f.getter("ShStructget1of2", inner)), f.state, pcs) == "value.#0.#1")
  }
}

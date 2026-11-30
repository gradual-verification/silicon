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
import viper.silicon.resources.{FieldID, PredicateID}
import viper.silicon.state.{BasicChunk, BasicChunkIdentifier, Heap, Identifier, State, Store}
import viper.silicon.state.terms.{App, BuiltinEquals, Combine, First, Forall, FullPerm, HeapDepFun, IntLiteral, Plus, Quantification, Second, Term, Unit => SnapshotUnit, Var, sorts}
import viper.silicon.verifier.Verifier
import viper.silver.ast

/** How the logger prints an application of a function whose precondition has resources. Such a function is applied
  * to the snapshot of these resources, so its application to the same arguments is another value in another heap.
  * The application in the heap of the state that is printed is printed as it is, and one in an earlier heap of the
  * path gets a name, like an earlier value of a variable or a field. */
class HeapDependentFunctionFormattingTests extends AnyFunSuite {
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

  // The fixture's states come without path conditions.
  private val noPcs = InsertionOrderedSet.empty[Term]

  /** A statement that starts at column 2 of `line`. */
  private def statement(line: Int): ast.Stmt =
    ast.LocalVarAssign(ast.LocalVar("x", ast.Int)(), ast.IntLit(0)())(pos = ast.TranslatedPosition(ast.SourcePosition(
      Paths.get("example.gobra"), ast.LineColumnPosition(line, 2), ast.LineColumnPosition(line, 7))))

  private class Fixture {
    private val variable = ast.LocalVar("c", ast.Ref)()
    /** The value of the variable `c`. */
    val c = Var(Identifier("c", "@", "0"), sorts.Ref, false)
    private val config = LogConfig.default()
    private val member = ast.Method("test", Nil, Nil, Nil, Nil, None)()
    // Formatting does not inspect the member's path-condition stack.
    val logger = new MemberSymbExLog(SymbExLog(config), config, member, null)

    /** What a resource holds. */
    def snapshot(id: Int): Var = Var(Identifier("$t", "@", id.toString), sorts.Snap, false)

    /** The instance `name(c)` of a predicate, which holds `snapshot`. */
    def instance(snapshot: Term, name: String = "Mem"): BasicChunk =
      BasicChunk(PredicateID, BasicChunkIdentifier(name), Seq(c), None, snapshot, None, FullPerm, None)

    /** The location `c.value`, which holds `snapshot`. */
    def field(snapshot: Term): BasicChunk =
      BasicChunk(FieldID, BasicChunkIdentifier("value"), Seq(c), None, snapshot, None, FullPerm, None)

    /** The state after the statement at `line`, in which the heap consists of `chunks`. The logger records which
      * chunks hold which snapshots, as the executor has it do after a statement. */
    def after(line: Int, chunks: BasicChunk*): State = {
      val state = State(
        g = Store(Seq[(ast.AbstractLocalVar, (Term, Option[ast.Exp]))](variable -> (c, None))),
        h = Heap(chunks),
        program = ast.Program(Nil, Nil, Nil, Nil, Nil, Nil)(),
        currentMember = None,
        currentBlock = None,
        predicateData = Map.empty,
        functionData = Map.empty)
      logger.populateSnaps(state, statement(line))
      state
    }

    /** `View(argument)` in the heap in which the resources of the precondition of `View` hold `snapshot`. */
    def view(snapshot: Term, argument: Term = c): Term =
      App(HeapDepFun(Identifier("View"), Seq(sorts.Snap, sorts.Ref), sorts.Int), Seq(snapshot, argument))

    def shown(term: Term, state: State): String = logger.formatTerm(term, state, noPcs)

    /** The definitions of names that are recorded for `line`. */
    def definitions(line: Int): Seq[String] = logger.auxiliaryAssigns.get(line).fold(Seq.empty[String])(_.toSeq)
  }

  test("an application in the heap of the state is printed as it is") {
    val f = new Fixture
    val state = f.after(2, f.instance(f.snapshot(1)))

    assert(f.shown(f.view(f.snapshot(1)), state) == "View(c)")
    assert(f.definitions(2).isEmpty)
  }

  test("an application in an earlier heap has a name, which is defined where that heap began") {
    val f = new Fixture
    f.after(2, f.instance(f.snapshot(1)))
    val later = f.after(3, f.instance(f.snapshot(2)))
    val (earlierView, laterView) = (f.view(f.snapshot(1)), f.view(f.snapshot(2)))

    assert(f.shown(laterView, later) == "View(c)")
    assert(f.shown(earlierView, later) == "Viewとcと_2_2")
    // e.g. the postcondition `View(c) == old(View(c)) + 1` of a call
    assert(f.shown(BuiltinEquals(laterView, Plus(earlierView, IntLiteral(1))), later) == "(View(c) == (Viewとcと_2_2 + 1))")
    assert(f.definitions(2) == Seq("Viewとcと_2_2 = View(c)"))
    assert(f.definitions(3).isEmpty)
  }

  test("an application is in the heap of the state if a chunk holds the snapshot or one that it is a part of") {
    val f = new Fixture
    f.after(2, f.instance(f.snapshot(1)))
    // Now a field holds a part of a snapshot, converted to the sort of the field, and another instance holds a
    // whole snapshot, of which the function is applied to a part.
    val part = First(f.snapshot(2))
    val state = f.after(3, f.field(part.convert(sorts.Int)), f.instance(f.snapshot(3), "Other"))

    assert(f.shown(f.view(part), state) == "View(c)")
    assert(f.shown(f.view(Second(f.snapshot(3))), state) == "View(c)")
    assert(f.shown(f.view(f.snapshot(1)), state) == "Viewとcと_2_2")
  }

  test("an application to the snapshots of several resources is named after the last of them to change") {
    val f = new Fixture
    def both(first: Int, second: Int): Term = Combine(f.snapshot(first), f.snapshot(second))
    f.after(2, f.instance(f.snapshot(1)), f.instance(f.snapshot(10), "Other"))
    f.after(3, f.instance(f.snapshot(1)), f.instance(f.snapshot(11), "Other"))
    val state = f.after(4, f.instance(f.snapshot(2)), f.instance(f.snapshot(11), "Other"))

    // both resources as the state has them
    assert(f.shown(f.view(both(2, 11)), state) == "View(c)")
    // The first resource as it was until the last statement, the second as it is: the heap after the statement at
    // line 3, and not the one after line 2, in which the second resource held another value.
    assert(f.shown(f.view(both(1, 11)), state) == "Viewとcと_3_2")
    assert(f.shown(f.view(both(1, 10)), state) == "Viewとcと_2_2")
    // a pure condition of the precondition contributes the unit
    assert(f.shown(f.view(Combine(SnapshotUnit, Combine(f.snapshot(1), f.snapshot(11)))), state) == "Viewとcと_3_2")
  }

  test("an application that does not depend on a heap that the logger knows is printed as it is") {
    val f = new Fixture
    f.after(2, f.instance(f.snapshot(1)))
    val state = f.after(3, f.instance(f.snapshot(2)))

    // a function without resources in its precondition
    assert(f.shown(f.view(SnapshotUnit), state) == "View(c)")
    // a snapshot that no chunk has held, e.g. of a quantified resource: nothing says that the heap has changed
    assert(f.shown(f.view(f.snapshot(7)), state) == "View(c)")
  }

  test("an application to a variable that a quantifier binds is not named") {
    val f = new Fixture
    f.after(2, f.instance(f.snapshot(1)))
    val state = f.after(3, f.instance(f.snapshot(2)))
    val bound = Var(Identifier("i", "@", "1"), sorts.Ref, false)
    val quantified = Quantification(Forall, Seq(bound), BuiltinEquals(f.view(f.snapshot(1), bound), IntLiteral(0)), Nil)

    // the name would stand for a value outside of the quantifier, where the variable has none
    assert(f.shown(quantified, state) == "forall i Ref :: ((View(i) == 0))")
    assert(f.definitions(2).isEmpty)
  }
}

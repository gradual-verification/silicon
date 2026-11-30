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
import viper.silicon.logger.{DomainFunctionRole, LogConfig, MemberSymbExLog, SymbExLog, SymbExLogger}
import viper.silicon.state.{DefaultSymbolConverter, Identifier, State, Store}
import viper.silicon.state.terms.{App, BuiltinEquals, IntLiteral, Less, Not, Term, Var}
import viper.silicon.verifier.Verifier
import viper.silver.ast

class AdtFormattingTests extends AnyFunSuite {
  override protected def withFixture(test: NoArgTest): Outcome = SymbExLogger.synchronized {
    val previousConfig = Verifier.config
    val previousRole = SymbExLogger.domainFunctionRole
    val previousLoggers = SymbExLogger.loggers.keySet.toSet
    Verifier.config = new Config(Seq())
    SymbExLogger.domainFunctionRole = Some((declaration, _) => roles.get(declaration.name))
    try super.withFixture(test)
    finally {
      SymbExLogger.domainFunctionRole = previousRole
      SymbExLogger.loggers.keys.filterNot(previousLoggers.contains).toList.foreach { logger =>
        SymbExLogger.loggers.remove(logger)
      }
      Verifier.config = previousConfig
    }
  }

  // Gobra's encoding of `ghost type list adt { Cons { head int; tail list }; Nil {} }`.
  private val adtName = "ADT$list_T"
  private val adtType = ast.DomainType(adtName, scala.collection.immutable.Map.empty)(Seq.empty)

  private def function(name: String, args: Seq[(String, ast.Type)], result: ast.Type, unique: Boolean = false) =
    ast.DomainFunc(name, args.map { case (arg, typ) => ast.LocalVarDecl(arg, typ)() }, result, unique)(domainName = adtName)

  private val cons = function(adtName + "_Cons_F", Seq("head" -> ast.Int, "tail" -> adtType), adtType)
  private val nil = function(adtName + "_Nil_F", Nil, adtType)
  private val head = function(adtName + "_headA", Seq("t" -> adtType), ast.Int)
  private val tail = function(adtName + "_tailA", Seq("t" -> adtType), adtType)
  private val tag = function(adtName + "_tag", Seq("t" -> adtType), ast.Int)
  private val consTag = function(adtName + "_Cons_F_tag", Nil, ast.Int, unique = true)
  private val nilTag = function(adtName + "_Nil_F_tag", Nil, ast.Int, unique = true)
  private val default = function(adtName + "_dflt", Nil, adtType)
  private val rank = function("rank$" + adtName, Seq("x" -> adtType), ast.Int)

  private val roles = Map[String, DomainFunctionRole](
    cons.name -> DomainFunctionRole.Constructor("Cons", Seq("head", "tail")),
    nil.name -> DomainFunctionRole.Constructor("Nil", Seq()),
    head.name -> DomainFunctionRole.Destructor("head"),
    tail.name -> DomainFunctionRole.Destructor("tail"),
    tag.name -> DomainFunctionRole.Tag,
    consTag.name -> DomainFunctionRole.ClauseTag("Cons"),
    nilTag.name -> DomainFunctionRole.ClauseTag("Nil"),
    default.name -> DomainFunctionRole.Default,
    rank.name -> DomainFunctionRole.Rank)

  private val program = ast.Program(
    Seq(ast.Domain(adtName, Seq(cons, nil, head, tail, tag, consTag, nilTag, default, rank), Nil)()),
    Nil, Nil, Nil, Nil, Nil)()

  private val converter = new DefaultSymbolConverter

  // Silicon's symbols for the functions, which carry their result sort, e.g. `ADT$list_T_headA[Int]`.
  private def app(function: ast.DomainFunc, args: Term*): Term = App(converter.toFunction(function, program), args)

  private val unknown = "🦁"

  // The fixture's state comes without path conditions.
  private val noPcs = InsertionOrderedSet.empty[Term]

  private class Fixture {
    private val local = ast.LocalVar("l", adtType)()
    val list = Var(Identifier("l", "@", "0"), converter.toSort(adtType), false)
    private val state = State(
      g = Store(local -> (list, None)),
      program = program,
      currentMember = None,
      currentBlock = None,
      predicateData = Map.empty,
      functionData = Map.empty)
    private val config = LogConfig.default()
    private val member = ast.Method("test", Nil, Nil, Nil, Nil, None)()
    // Formatting does not inspect the member's path-condition stack.
    private val logger = new MemberSymbExLog(SymbExLog(config), config, member, null)

    def format(term: Term): String = logger.formatTerm(term, state, noPcs)
  }

  test("constructor applications are printed as literals with the clause's field names") {
    val f = new Fixture
    assert(f.format(app(cons, IntLiteral(1), app(nil))) == "Cons{head: 1, tail: Nil{}}")
    assert(f.format(BuiltinEquals(f.list, app(cons, IntLiteral(1), f.list))) == "(l == Cons{head: 1, tail: l})")
  }

  test("destructor applications are printed as field accesses") {
    val f = new Fixture
    assert(f.format(app(head, app(tail, f.list))) == "l.tail.head")
    assert(f.format(app(head, app(cons, IntLiteral(1), app(nil)))) == "Cons{head: 1, tail: Nil{}}.head")
  }

  test("comparisons of a value's tag with a clause's tag are printed as discriminators") {
    val f = new Fixture
    assert(f.format(BuiltinEquals(app(tag, f.list), app(consTag))) == "l.isCons")
    assert(f.format(BuiltinEquals(app(nilTag), app(tag, app(tail, f.list)))) == "l.tail.isNil")
    assert(f.format(Not(BuiltinEquals(app(tag, f.list), app(nilTag)))) == "(!l.isNil)")
  }

  test("the rank of a value is printed as its length") {
    val f = new Fixture
    assert(f.format(Less(IntLiteral(1), app(rank, f.list))) == "(1 < len(l))")
  }

  test("the default value and tags outside a discriminator are marked unknown") {
    val f = new Fixture
    assert(f.format(BuiltinEquals(f.list, app(default))).contains(unknown))
    assert(f.format(BuiltinEquals(app(tag, f.list), IntLiteral(0))).contains(unknown))
    assert(f.format(BuiltinEquals(app(consTag), app(nilTag))).contains(unknown))
  }

  test("without the front end's roles, ADT domain functions keep their encoded names") {
    val f = new Fixture
    SymbExLogger.domainFunctionRole = None
    assert(f.format(app(head, f.list)) == adtName + "_headA[Int](l)")
    assert(f.format(BuiltinEquals(app(tag, f.list), app(consTag))) ==
      "(" + adtName + "_tag[Int](l) == " + adtName + "_Cons_F_tag[Int]())")
  }

  test("domain functions without a role keep their encoded names") {
    val f = new Fixture
    SymbExLogger.domainFunctionRole = Some((_, _) => None)
    assert(f.format(app(rank, f.list)) == "rank$" + adtName + "[Int](l)")
  }

  test("roles are looked up for the member whose log is printed, e.g. to qualify constructors") {
    val f = new Fixture
    SymbExLogger.domainFunctionRole = Some { (declaration, member) =>
      roles.get(declaration.name).map {
        case DomainFunctionRole.Constructor(clause, fields) => DomainFunctionRole.Constructor(member.name + "." + clause, fields)
        case role => role
      }
    }
    assert(f.format(app(cons, IntLiteral(1), app(nil))) == "test.Cons{head: 1, tail: test.Nil{}}")
  }
}

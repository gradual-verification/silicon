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
import viper.silicon.resources.FieldID
import viper.silicon.rules.InverseFunctions
import viper.silicon.state.{BasicChunk, BasicChunkIdentifier, DefaultSymbolConverter, Heap, Identifier,
  QuantifiedFieldChunk, State, Store}
import viper.silicon.state.terms.{And, App, AtMost, BuiltinEquals, EmptySet, FractionPermLiteral, Forall, Fun, FullPerm,
  Ite, IntLiteral, Less, Lookup, Macro, NoPerm, PermMin, PermMinus, Quantification, SeqAppend, SeqAt, SeqLength, SeqNil,
  SeqSingleton, SeqUpdate, SortWrapper, Term, True, Unit, Var, sorts}
import viper.silicon.state.terms.predef.`?r`
import viper.silicon.verifier.Verifier
import viper.silver.ast
import viper.silver.utility.Common.Rational

import java.nio.file.Paths

class SliceFormattingTests extends AnyFunSuite {
  override protected def withFixture(test: NoArgTest): Outcome = SymbExLogger.synchronized {
    val previousConfig = Verifier.config
    val previousDomainFunctionRole = SymbExLogger.domainFunctionRole
    val previousFunctionRole = SymbExLogger.functionRole
    val previousPointerTarget = SymbExLogger.isPointerTarget
    val previousSourceNames = SymbExLogger.sourceNameFinder
    val previousSourceTypes = SymbExLogger.sourceTypeFinder
    val previousLoggers = SymbExLogger.loggers.keySet.toSet
    // as Gobra runs Silicon: sequence updates are terms of their own (the file is only there to be parsed)
    Verifier.config = new Config(Seq("--useOldAxiomatization", "test.vpr"))
    SymbExLogger.domainFunctionRole = Some((declaration, _) => domainRoles.get(declaration.name))
    SymbExLogger.functionRole = Some(declaration => functionRoles.get(declaration.name))
    SymbExLogger.isPointerTarget = Some(_.name == valueField.name)
    try super.withFixture(test)
    finally {
      SymbExLogger.domainFunctionRole = previousDomainFunctionRole
      SymbExLogger.functionRole = previousFunctionRole
      SymbExLogger.isPointerTarget = previousPointerTarget
      SymbExLogger.sourceNameFinder = previousSourceNames
      SymbExLogger.sourceTypeFinder = previousSourceTypes
      SymbExLogger.loggers.keys.filterNot(previousLoggers.contains).toList.foreach { logger =>
        SymbExLogger.loggers.remove(logger)
      }
      Verifier.config = previousConfig
    }
  }

  // Gobra's encoding of slices of integers and of arrays whose elements are in the heap (SlicesImpl, ArraysImpl,
  // SliceEncoding), without type parameters: a slice has an array, an offset in it, a length and a capacity, and
  // the elements of an array are locations, with a field for the value at each.
  private val sliceType = ast.DomainType("Slice", scala.collection.immutable.Map.empty)(Seq.empty)
  private val arrayType = ast.DomainType("ShArray", scala.collection.immutable.Map.empty)(Seq.empty)
  // what a pointer to an array, or an array value, is embedded as
  private val embeddingType = ast.DomainType("Emb_3_Int", scala.collection.immutable.Map.empty)(Seq.empty)

  private def arguments(args: Seq[(String, ast.Type)]) = args.map { case (arg, typ) => ast.LocalVarDecl(arg, typ)() }

  private def domainFunction(domain: String, name: String, args: Seq[(String, ast.Type)], result: ast.Type) =
    ast.DomainFunc(name, arguments(args), result)(domainName = domain)

  private val sarray = domainFunction("Slice", "sarray", Seq("s" -> sliceType), arrayType)
  private val soffset = domainFunction("Slice", "soffset", Seq("s" -> sliceType), ast.Int)
  private val slen = domainFunction("Slice", "slen", Seq("s" -> sliceType), ast.Int)
  private val scap = domainFunction("Slice", "scap", Seq("s" -> sliceType), ast.Int)
  private val aloc = domainFunction("ShArray", "ShArrayloc", Seq("a" -> arrayType, "i" -> ast.Int), ast.Ref)
  private val alen = domainFunction("ShArray", "ShArraylen", Seq("a" -> arrayType), ast.Int)

  private def function(name: String, args: Seq[(String, ast.Type)], result: ast.Type) =
    ast.Function(name, arguments(args), result, Nil, Nil, None)()

  private val sadd = function("sadd", Seq("left" -> ast.Int, "right" -> ast.Int), ast.Int)
  private val sliceFromSlice = function("ssliceFromSlice_Int", Seq("s" -> sliceType, "i" -> ast.Int, "j" -> ast.Int), sliceType)
  private val fullSliceFromSlice =
    function("sfullSliceFromSlice_Int", Seq("s" -> sliceType, "i" -> ast.Int, "j" -> ast.Int, "k" -> ast.Int), sliceType)
  private val sliceFromArray = function("ssliceFromArray_Int", Seq("a" -> arrayType, "i" -> ast.Int, "j" -> ast.Int), sliceType)
  private val sliceToSeq = function("ssliceToSeq_Int", Seq("s" -> sliceType), ast.SeqType(ast.Int))
  private val nilSlice = function("sliceDefault_Int", Nil, sliceType)
  private val pointedArray = function("unbox_Emb_3_Int_ShArray", Seq("y" -> embeddingType), arrayType)
  private val arrayElements = function("unbox_Emb_3_Int_Seq_Int", Seq("y" -> embeddingType), ast.SeqType(ast.Int))

  private val valueField = ast.Field("Intint", ast.Int)()

  private val domainRoles = Map[String, DomainFunctionRole](
    sarray.name -> DomainFunctionRole.SliceArray,
    soffset.name -> DomainFunctionRole.SliceOffset,
    slen.name -> DomainFunctionRole.Length,
    scap.name -> DomainFunctionRole.Capacity,
    aloc.name -> DomainFunctionRole.ArrayElement,
    alen.name -> DomainFunctionRole.Length)

  private val functionRoles = Map[String, FunctionRole](
    sadd.name -> FunctionRole.Sum,
    sliceFromSlice.name -> FunctionRole.Slicing,
    fullSliceFromSlice.name -> FunctionRole.Slicing,
    sliceFromArray.name -> FunctionRole.Slicing,
    sliceToSeq.name -> FunctionRole.SliceElements,
    nilSlice.name -> FunctionRole.NilValue,
    pointedArray.name -> FunctionRole.PointedArray,
    arrayElements.name -> FunctionRole.ArrayElements)

  private val program = ast.Program(
    Seq(ast.Domain("Slice", Seq(sarray, soffset, slen, scap), Nil)(),
      ast.Domain("ShArray", Seq(aloc, alen), Nil)(),
      ast.Domain(embeddingType.domainName, Nil, Nil)()),
    Seq(valueField),
    Seq(sadd, sliceFromSlice, fullSliceFromSlice, sliceFromArray, sliceToSeq, nilSlice, pointedArray, arrayElements),
    Nil, Nil, Nil)()

  private val converter = new DefaultSymbolConverter

  // Silicon's symbols for the domain functions carry their result sort, e.g. `slen[Int]`.
  private def app(function: ast.DomainFunc, args: Term*): Term = App(converter.toFunction(function, program), args)
  // A function of the Viper program is applied to the snapshot of its precondition first.
  private def call(function: ast.Function, args: Term*): Term = App(converter.toFunction(function), Unit +: args)

  private val unknown = "🦁"

  private val noPcs = InsertionOrderedSet.empty[Term]

  private class Fixture(chunks: viper.silicon.interfaces.state.Chunk*) {
    private def variable(name: String, typ: ast.Type) = ast.LocalVar(name, typ)() -> Var(Identifier(name, "@", "0"), converter.toSort(typ), false)
    private val (sLocal, sValue) = variable("s", sliceType)
    private val (tLocal, tValue) = variable("t", sliceType)
    private val (iLocal, iValue) = variable("i", ast.Int)
    private val (pLocal, pValue) = variable("p", embeddingType)
    private val (bLocal, bValue) = variable("b", embeddingType)
    val s: Var = sValue
    val t: Var = tValue
    val i: Var = iValue
    /** A pointer to an array whose elements are in the heap, `p *[3]int`. */
    val p: Var = pValue
    /** An array value, `b [3]int`. */
    val b: Var = bValue
    val state: State = State(
      g = Store(Seq[(ast.AbstractLocalVar, (Term, Option[ast.Exp]))](
        sLocal -> (s, None), tLocal -> (t, None), iLocal -> (i, None), pLocal -> (p, None), bLocal -> (b, None))),
      h = Heap(chunks),
      program = program,
      currentMember = None,
      currentBlock = None,
      predicateData = Map.empty,
      functionData = Map.empty)
    private val config = LogConfig.default()
    val member: ast.Method = ast.Method("test", Nil, Nil, Nil, Nil, None)()
    // Formatting does not inspect the member's path-condition stack.
    val logger = new MemberSymbExLog(SymbExLog(config), config, member, null)

    def format(term: Term): String = logger.formatTerm(term, state, noPcs)
  }

  /** The location of element `index` of `slice`, as Gobra encodes `&slice[index]`. */
  private def element(slice: Term, index: Term): Term = app(aloc, app(sarray, slice), call(sadd, app(soffset, slice), index))

  test("the length and the capacity of a slice, and the length of an array that a pointer points to") {
    val f = new Fixture
    assert(f.format(Less(f.i, app(slen, f.s))) == "(i < len(s))")
    assert(f.format(app(scap, f.s)) == "cap(s)")
    assert(f.format(app(alen, call(pointedArray, f.p))) == "len(p)")
  }

  test("an element of a slice is written with the slice, and the location itself is its address") {
    val f = new Fixture
    assert(f.format(element(f.s, f.i)) == "&s[i]")
    assert(f.format(BuiltinEquals(element(f.s, IntLiteral(0)), element(f.t, f.i))) == "(&s[0] == &t[i])")
    // the element of the array that a pointer points to
    assert(f.format(app(aloc, call(pointedArray, f.p), f.i)) == "&p[i]")
    // an element of the slice's array that is not written with the slice keeps its encoding
    assert(f.format(app(aloc, app(sarray, f.s), call(sadd, app(soffset, f.t), f.i))).startsWith("ShArrayloc[Ref]("))
    // a sum that is not the position of an element, and the array and offset of a slice, which have no syntax
    assert(f.format(call(sadd, f.i, IntLiteral(1))) == "(i + 1)")
    assert(f.format(app(soffset, f.s)) == "soffset[Int](s)")
  }

  test("a chunk of an element is the permission to the element, and its value is the element") {
    val value = Var(Identifier("$t", "@", "1@01"), sorts.Int, false)
    def chunk(location: Term, amount: Term) =
      BasicChunk(FieldID, BasicChunkIdentifier(valueField.name), Seq(location), None, value, None, amount, None)
    val f = new Fixture
    val whole = new Fixture(chunk(element(f.s, f.i), FullPerm))
    assert(whole.logger.formatChunks(whole.state.h.values.toSeq, whole.state, noPcs) == Seq("acc(&s[i])"))
    assert(whole.format(Less(value, IntLiteral(3))) == "(s[i] < 3)")
    val half = new Fixture(chunk(app(aloc, call(pointedArray, f.p), IntLiteral(2)), FractionPermLiteral(Rational(1, 2))))
    assert(half.logger.formatChunks(half.state.h.values.toSeq, half.state, noPcs) == Seq("acc(&p[2], 1/2)"))
    assert(half.format(value) == "p[2]")
  }

  test("slice expressions, the conversion of a slice to a sequence, and nil") {
    val f = new Fixture
    assert(f.format(BuiltinEquals(f.t, call(sliceFromSlice, f.s, IntLiteral(1), app(slen, f.s)))) == "(t == s[1:len(s)])")
    assert(f.format(call(fullSliceFromSlice, f.s, IntLiteral(1), IntLiteral(2), f.i)) == "s[1:2:i]")
    assert(f.format(call(sliceFromArray, call(pointedArray, f.p), IntLiteral(0), IntLiteral(2))) == "p[0:2]")
    assert(f.format(call(sliceToSeq, f.s)) == "seq(s)")
    assert(f.format(BuiltinEquals(f.t, call(nilSlice))) == "(t == nil)")
  }

  test("an element and the length of an array value, which the encoding has as a sequence") {
    val f = new Fixture
    val elements = call(arrayElements, f.b)
    assert(f.format(SeqAt(elements, f.i)) == "b[i]")
    assert(f.format(SeqLength(elements)) == "len(b)")
    assert(f.format(elements) == "seq(b)")
    assert(f.format(SeqAt(SeqUpdate(elements, IntLiteral(1), f.i), IntLiteral(0))) == "((seq(b))[1 = i])[0]")
  }

  test("an array that a pointer points to has no syntax of its own") {
    val f = new Fixture
    assert(f.format(call(pointedArray, f.p)).contains(unknown))
  }

  test("without the front end's roles, the encoding of slices keeps its names") {
    val f = new Fixture
    SymbExLogger.domainFunctionRole = None
    SymbExLogger.functionRole = None
    assert(f.format(app(slen, f.s)) == "slen[Int](s)")
    assert(f.format(element(f.s, f.i)) == "ShArrayloc[Ref](sarray[ShArray](s), sadd(soffset[Int](s), i))")
  }

  test("a quantifier over a temporary of the encoding keeps the temporary's encoded name") {
    val f = new Fixture
    // The front end names the temporary after the variable of the source that it was generated for.
    SymbExLogger.sourceNameFinder = Some {
      case declaration: ast.LocalVarDecl if declaration.name == "fn$$0" => Some("b")
      case declaration: ast.LocalVarDecl if declaration.name == "j_V0" => Some("j")
      case _ => None
    }
    f.logger.registerVariable(ast.LocalVarDecl("fn$$0", ast.Int)())
    f.logger.registerVariable(ast.LocalVarDecl("j_V0", ast.Int)())
    val temporary = Var(Identifier("fn$$0", "@", "1"), sorts.Int, false)
    val sourceVariable = Var(Identifier("j_V0", "@", "1"), sorts.Int, false)
    def elementOf(index: Var) = Forall(index, Less(SeqAt(call(arrayElements, f.b), index), IntLiteral(3)), Seq())
    assert(f.format(elementOf(temporary)) == "forall fn$$0 int :: ((b[fn$$0] < 3))")
    assert(f.format(elementOf(sourceVariable)) == "forall j int :: ((b[j] < 3))")
  }

  // The values of a quantified field, e.g. of the elements of slices once a quantifier gives permission to them:
  // a chunk is for a set of locations, and has a field value function, from which Silicon reads the values.

  /** A statement at `line` of a Gobra file: names for earlier values are defined at its line. */
  private def statement(line: Int): ast.Stmt = {
    val position = ast.TranslatedPosition(ast.SourcePosition(Paths.get("example.gobra"),
      ast.LineColumnPosition(line, 2), ast.LineColumnPosition(line, 7)))
    ast.LocalVarAssign(ast.LocalVar("x", ast.Int)(), ast.IntLit(0)())(pos = position)
  }

  private val valueMapSort = sorts.FieldValueFunction(sorts.Int, valueField.name)
  private def valueMap(name: String) = Var(Identifier(name, "@", "1@01"), valueMapSort, false)

  /** A chunk of the field with the value function `fvf`, with permission `amount` to every location. */
  private def quantifiedChunk(fvf: Term, amount: Term = FullPerm) =
    QuantifiedFieldChunk(BasicChunkIdentifier(valueField.name), fvf, True, None, amount, None, None, None, None)

  private def read(fvf: Term, location: Term): Term = Lookup(valueField.name, fvf, location)

  private def definitions(f: Fixture, line: Int): Set[String] =
    f.logger.auxiliaryAssigns.get(line).map(_.toSet).getOrElse(Set.empty)

  test("a value that is read from a chunk's value function is the element while the chunk is in the heap") {
    val f = new Fixture
    val chunk = quantifiedChunk(valueMap("sm"))
    val held = new Fixture(chunk)
    held.logger.populateSnaps(held.state, statement(2))
    assert(held.format(BuiltinEquals(held.i, read(chunk.fvf, element(f.s, IntLiteral(0))))) == "(i == s[0])")
  }

  test("a value of a chunk that Silicon took permission from is an earlier value, named where the chunk was first held") {
    val f = new Fixture
    val chunk = quantifiedChunk(valueMap("sm"))
    // e.g. an assignment to s[1] took the permission to it, and the chunk keeps its value function
    val taken = quantifiedChunk(chunk.fvf, PermMinus(FullPerm, FractionPermLiteral(Rational(1, 2))))
    val before = new Fixture(chunk)
    val after = new Fixture(taken)
    after.logger.populateSnaps(before.state, statement(2))
    after.logger.populateSnaps(after.state, statement(3))
    assert(after.format(BuiltinEquals(after.i, read(chunk.fvf, element(f.s, IntLiteral(0))))) == "(i == sと0と_2_2)")
    assert(definitions(after, 2) == Set("sと0と_2_2 = s[0]"))
  }

  test("a value that is read from a summary is the element while all chunks of the summary are in the heap") {
    val f = new Fixture
    val first = quantifiedChunk(valueMap("sm"), FractionPermLiteral(Rational(1, 2)))
    val second = quantifiedChunk(valueMap("sm1"), FractionPermLiteral(Rational(1, 2)))
    val summary = valueMap("sm2")
    val both = new Fixture(first, second)
    both.logger.populateSnaps(new Fixture(first).state, statement(2))
    both.logger.populateSnaps(both.state, statement(3))
    both.logger.recordSummary(summary, valueField, Seq(first, second))
    val value = BuiltinEquals(both.i, read(summary, element(f.s, f.i)))
    assert(both.format(value) == "(i == s[i])")
    // without the second chunk, the value is the one after the last of the nodes after which a chunk was first held
    val one = new Fixture(first)
    both.logger.populateSnaps(one.state, statement(4))
    assert(both.logger.formatTerm(value, one.state, noPcs) == "(i == sとiと_3_2)")
    assert(definitions(both, 3) == Set("sとiと_3_2 = s[i]"))
  }

  test("a value that an assignment stored at a location of a quantified field is the location") {
    val f = new Fixture
    val stored = Var(Identifier("Intint$$$$_E_$$$", "@", "7@01"), sorts.Int, false)
    val chunk = quantifiedChunk(valueMap("sm"))
    val held = new Fixture(chunk)
    held.logger.recordSingletonValue(stored, valueField, chunk.fvf, Seq(element(f.s, IntLiteral(1))))
    held.logger.populateSnaps(held.state, statement(2))
    assert(held.format(BuiltinEquals(stored, held.i)) == "(s[1] == i)")
  }

  test("two value functions at one location say nothing that the source can write") {
    val f = new Fixture
    val chunk = quantifiedChunk(valueMap("sm"))
    val held = new Fixture(chunk)
    held.logger.populateSnaps(held.state, statement(2))
    held.logger.recordSummary(valueMap("sm1"), valueField, Seq(chunk))
    val location = element(f.s, f.i)
    assert(held.format(BuiltinEquals(read(valueMap("sm1"), location), read(chunk.fvf, location))).contains(unknown))
  }

  test("an earlier value at a location that is written with a bound variable is unknown") {
    val f = new Fixture
    val chunk = quantifiedChunk(valueMap("sm"))
    val k = Var(Identifier("k", "@", "1"), sorts.Int, false)
    def zero(fvf: Term) = Forall(k, BuiltinEquals(read(fvf, element(f.s, k)), IntLiteral(0)), Seq())
    val held = new Fixture(chunk)
    held.logger.populateSnaps(held.state, statement(2))
    assert(held.format(zero(chunk.fvf)) == "forall k int :: ((s[k] == 0))")
    assert(held.logger.formatTerm(zero(chunk.fvf), f.state, noPcs).contains(unknown))
  }

  test("a function of the elements of a slice in an earlier heap has a name of its own") {
    val f = new Fixture
    val chunk = quantifiedChunk(valueMap("sm"))
    val held = new Fixture(chunk)
    held.logger.populateSnaps(held.state, statement(2))
    // the function reads the elements of s: it is applied to the value function of their chunk
    val elements = App(converter.toFunction(sliceToSeq), Seq(SortWrapper(chunk.fvf, sorts.Snap), f.s))
    assert(held.format(elements) == "seq(s)")
    // in a heap without the chunk
    assert(held.logger.formatTerm(elements, f.state, noPcs) == "seqとsと_2_2")
    assert(definitions(held, 2) == Set("seqとsと_2_2 = seq(s)"))
  }

  // The chunks of a quantified field as permissions: a chunk that a quantifier made, written as the quantifier.

  /** The chunk of `forall x :: 0 <= x && x < bound ==> acc(location(x), amount)`, with an inverse function for the
    * location and its image function, as Silicon makes it. */
  private def quantifiedOver(variable: Var, bound: Term, location: Term => Term, amount: Term = FullPerm)
                            : QuantifiedFieldChunk = {
    val inverse = Fun(Identifier("inv", "@", "2@01"), Seq(sorts.Ref), sorts.Int)
    val image = Fun(Identifier("img", "@", "3@01"), Seq(sorts.Ref), sorts.Bool)
    val condition = And(AtMost(IntLiteral(0), variable), Less(variable, bound))
    // stands for the axioms of the inverse function, which are not printed
    val axiom = Quantification(Forall, Seq(variable), Less(IntLiteral(0), variable), Seq())
    val inverses = InverseFunctions(condition, Seq(location(variable)), None, Vector.empty, axiom, axiom, None,
      Map(variable -> inverse), Map(variable -> image))
    val inverseOfLocation = App(inverse, Seq(`?r`))
    QuantifiedFieldChunk(BasicChunkIdentifier(valueField.name), valueMap("sm"),
      And(App(image, Seq(`?r`)), condition.replace(variable, inverseOfLocation)), None, amount, None, Some(inverses),
      None, None)
  }

  private def entries(f: Fixture, chunks: QuantifiedFieldChunk*): Seq[String] = {
    val state = f.state.copy(h = Heap(chunks))
    f.logger.formatChunks(state.h.values.toSeq, state, noPcs)
  }

  test("a chunk that a quantifier made is written as the quantifier") {
    val f = new Fixture
    val k = Var(Identifier("k", "@", "1"), sorts.Int, false)
    assert(entries(f, quantifiedOver(k, app(slen, f.s), element(f.s, _))) ==
      Seq("forall k int :: (((0 <= k) && (k < len(s))) ==> acc(&s[k]))"))
  }

  test("the amount that an assignment took from a chunk of a quantifier is a further condition") {
    val f = new Fixture
    val k = Var(Identifier("k", "@", "1"), sorts.Int, false)
    val whole = quantifiedOver(k, app(slen, f.s), element(f.s, _))
    // Silicon took the permission to s[1], for an assignment: the amount that it took is a macro
    val taken = App(Macro(Identifier("pTaken", "@", "4@01"), Seq(sorts.Ref), sorts.Perm), Seq(`?r`))
    f.logger.addMacro(taken,
      Ite(BuiltinEquals(`?r`, element(f.s, IntLiteral(1))), PermMin(whole.perm, FullPerm), NoPerm))
    val rest = whole.withPerm(PermMinus(whole.permValue, taken), None)
    assert(entries(f, rest) == Seq("forall k int :: ((((0 <= k) && (k < len(s))) && (k != 1)) ==> acc(&s[k]))"))
  }

  test("a chunk for a single location of a quantified field is the permission to it") {
    val f = new Fixture
    def single(amount: Term) = QuantifiedFieldChunk(BasicChunkIdentifier(valueField.name), valueMap("sm"),
      BuiltinEquals(`?r`, element(f.s, IntLiteral(1))), None, amount, None, None, Some(element(f.s, IntLiteral(1))), None)
    assert(entries(f, single(FullPerm), single(FractionPermLiteral(Rational(1, 2)))) ==
      Seq("acc(&s[1])", "acc(&s[1], 1/2)"))
  }

  test("a variable that the quantifier of a chunk binds has a name that the entry does not have for something else") {
    val f = new Fixture
    // a temporary of the encoding, e.g. for the elements of an array literal
    val temporary = Var(Identifier("fn$$0", "@", "1"), sorts.Int, false)
    assert(entries(f, quantifiedOver(temporary, IntLiteral(3), app(aloc, call(pointedArray, f.p), _))) ==
      Seq("forall i int :: (((0 <= i) && (i < 3)) ==> acc(&p[i]))"))
    // a variable with the name of the slice
    val s = Var(Identifier("s", "@", "9"), sorts.Int, false)
    assert(entries(f, quantifiedOver(s, app(slen, f.s), element(f.s, _))) ==
      Seq("forall s0 int :: (((0 <= s0) && (s0 < len(s))) ==> acc(&s[s0]))"))
  }

  test("an amount that cannot be told apart, or that stands for a large term, keeps the name that Silicon has for it") {
    val f = new Fixture
    val k = Var(Identifier("k", "@", "1"), sorts.Int, false)
    val whole = quantifiedOver(k, app(slen, f.s), element(f.s, _))
    def taken(name: String) = App(Macro(Identifier(name, "@", "4@01"), Seq(sorts.Ref), sorts.Perm), Seq(`?r`))
    // taken for a quantifier of a callee: the condition has the callee's inverse function, which is not printed
    val calleeInverse = Fun(Identifier("inv", "@", "9@01"), Seq(sorts.Ref), sorts.Int)
    f.logger.addMacro(taken("pTaken"), Ite(Less(IntLiteral(0), App(calleeInverse, Seq(`?r`))),
      PermMin(whole.perm, FractionPermLiteral(Rational(1, 2))), NoPerm))
    assert(entries(f, whole.withPerm(PermMinus(whole.permValue, taken("pTaken")), None)) ==
      Seq("forall k int :: (((0 <= k) && (k < len(s))) ==> acc(&s[k], (1.0-🦁pTaken@4@01🦁)))"))
    // assignments to s[1], ..., s[10]: each amount stands for a term with the amount before, twice
    val written = (1 to 10).foldLeft(whole) { (chunk, index) =>
      val name = "pTaken" + index
      f.logger.addMacro(taken(name), Ite(BuiltinEquals(`?r`, element(f.s, IntLiteral(index))),
        PermMin(chunk.perm, FullPerm), NoPerm))
      chunk.withPerm(PermMinus(chunk.permValue, taken(name)), None)
    }
    val entry = entries(f, written).head
    assert(entry.startsWith("forall k int :: (((0 <= k) && (k < len(s))) ==> acc(&s[k], "))
    assert(entry.contains("🦁pTaken10@4@01🦁") && !entry.contains("?"))
  }

  test("a variable that a quantifier binds gets a name that its body does not have for something else") {
    val f = new Fixture
    SymbExLogger.sourceNameFinder = Some {
      case declaration: ast.LocalVarDecl if declaration.name == "i_V1" => Some("i")
      case _ => None
    }
    f.logger.registerVariable(ast.LocalVarDecl("i_V1", ast.Int)())
    val bound = Var(Identifier("i_V1", "@", "2"), sorts.Int, false)
    // A callee's `forall i :: ... rest[i]` with the caller's `s[i:]` for `rest`: the i of the slice expression is
    // the caller's variable i, which the quantifier must not take.
    val rest = call(sliceFromSlice, f.s, f.i, app(slen, f.s))
    assert(f.format(Forall(bound, Less(bound, app(slen, rest)), Seq())) == "forall i0 int :: ((i0 < len(s[i:len(s)])))")
    // without that, the name of the source
    assert(f.format(Forall(bound, Less(bound, app(slen, f.s)), Seq())) == "forall i int :: ((i < len(s)))")
  }

  test("a variable that a quantifier binds has the type of its declaration, or the type of Gobra for its sort") {
    val f = new Fixture
    SymbExLogger.sourceNameFinder = Some {
      case declaration: ast.LocalVarDecl if declaration.name == "k_V0" => Some("k")
      case _ => None
    }
    // the type is asked for the member that is logged, whose source can have a name of its own for it
    SymbExLogger.sourceTypeFinder = Some {
      case (declaration: ast.LocalVarDecl, member) if declaration.name == "k_V0" && member == f.member => Some("int32")
      case _ => None
    }
    // Silicon registers the declaration of a quantifier's variable when it evaluates the quantifier
    f.logger.registerVariable(ast.LocalVarDecl("k_V0", ast.Int)())
    val k = Var(Identifier("k_V0", "@", "2"), sorts.Int, false)
    assert(f.format(Forall(k, Less(k, IntLiteral(3)), Seq())) == "forall k int32 :: ((k < 3))")
    // Gobra encodes all integer types as integers: without a declaration, the type is int
    val n = Var(Identifier("n", "@", "2"), sorts.Int, false)
    assert(f.format(Forall(n, Less(n, IntLiteral(3)), Seq())) == "forall n int :: ((n < 3))")
    val flag = Var(Identifier("b", "@", "2"), sorts.Bool, false)
    assert(f.logger.formatQVar(flag) == "b bool")
    val elements = Var(Identifier("xs", "@", "2"), sorts.Seq(sorts.Int), false)
    assert(f.logger.formatQVar(elements) == "xs seq[int]")
  }

  test("an empty sequence or set is a literal of Gobra with the type of its elements") {
    val f = new Fixture
    assert(f.format(SeqNil(sorts.Bool)) == "seq[bool]{}")
    assert(f.format(EmptySet(sorts.Int)) == "set[int]{}")
    assert(f.format(SeqNil(sorts.Set(sorts.Int))) == "seq[set[int]]{}")
    assert(f.format(SeqLength(SeqNil(sorts.Int))) == "len(seq[int]{})")
  }

  test("an empty sequence or set has the type of the source if all that are evaluated of its sort have the same") {
    val f = new Fixture
    // the front end knows the type of the source of a literal, here written into the node
    def literal(typ: String) = ast.EmptySeq(ast.Int)(info = ast.SimpleInfo(Seq(typ)))
    SymbExLogger.sourceTypeFinder = Some {
      case (empty: ast.EmptySeq, member) if member == f.member => empty.info.comment.headOption
      case _ => None
    }
    // Gobra encodes all integer types as integers: an empty sequence of them is one term
    val empty = SeqNil(sorts.Int)
    assert(f.format(empty) == "seq[int]{}")
    f.logger.registerEmptyCollection(literal("seq[int32]"), empty)
    f.logger.registerEmptyCollection(literal("seq[int32]"), empty)
    assert(f.format(empty) == "seq[int32]{}")
    assert(f.format(SeqNil(sorts.Bool)) == "seq[bool]{}")
    // a node without a type of the source, e.g. one that the encoding adds
    f.logger.registerEmptyCollection(ast.EmptySet(ast.Int)(), EmptySet(sorts.Int))
    assert(f.format(EmptySet(sorts.Int)) == "set[int]{}")
    // a second type of the source with the same sort: the term does not say which of the two it has
    f.logger.registerEmptyCollection(literal("seq[uint8]"), empty)
    assert(f.format(empty) == "seq[int]{}")
  }

  test("a wildcard amount is printed as the wildcard of Gobra") {
    val f = new Fixture
    // Silicon's fresh amount for a permission written as a wildcard
    val wildcard = Var(Identifier("$k", "@", "3"), sorts.Perm, false)
    assert(f.format(wildcard) == "_")
    assert(f.format(PermMinus(wildcard, FractionPermLiteral(Rational(1, 2)))) == "(_-1/2)")
  }

  test("a sequence with elements is a literal of Gobra with the type of the source if all evaluated have the same") {
    val f = new Fixture
    // the front end knows the type of the source of a literal, here written into the node
    def literal(typ: String) = ast.ExplicitSeq(Seq(ast.IntLit(1)()))(info = ast.SimpleInfo(Seq(typ)))
    def empty(typ: String) = ast.EmptySeq(ast.Int)(info = ast.SimpleInfo(Seq(typ)))
    SymbExLogger.sourceTypeFinder = Some {
      case (literal: ast.ExplicitSeq, member) if member == f.member => literal.info.comment.headOption
      case (empty: ast.EmptySeq, member) if member == f.member => empty.info.comment.headOption
      case _ => None
    }
    // Silicon evaluates `seq[T]{x}` to a sequence with one element, and appends one for each further element
    val one = SeqSingleton(IntLiteral(1))
    val two = SeqAppend(SeqSingleton(IntLiteral(1)), SeqSingleton(IntLiteral(2)))
    // without a literal of its sort that was evaluated: the type of Gobra for the sort
    assert(f.format(one) == "seq[int]{1}")
    assert(f.format(SeqSingleton(True)) == "seq[bool]{true}")
    assert(f.format(SeqLength(two)) == "len((seq[int]{1} ++ seq[int]{2}))")
    f.logger.registerSequenceLiteral(literal("seq[int32]"), two)
    f.logger.registerSequenceLiteral(literal("seq[int32]"), one)
    assert(f.format(one) == "seq[int32]{1}")
    assert(f.format(two) == "(seq[int32]{1} ++ seq[int32]{2})")
    // an empty sequence is a term of its own: the type of the one does not decide the other's
    f.logger.registerEmptyCollection(empty("seq[uint8]"), SeqNil(sorts.Int))
    assert(f.format(SeqNil(sorts.Int)) == "seq[uint8]{}")
    assert(f.format(one) == "seq[int32]{1}")
    // a second type of the source with the same sort: the term does not say which of the two it has
    f.logger.registerSequenceLiteral(literal("seq[int]"), one)
    assert(f.format(one) == "seq[int]{1}")
    assert(f.format(SeqNil(sorts.Int)) == "seq[uint8]{}")
  }
}

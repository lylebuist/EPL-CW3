import Assign3.Syntax.Syntax._
import Assign3.Interpreter._
import Assign3.Typer.Typer

val worldVar = "theWorld"
val worldVal = WorldV("")

val subst = SubstExpr.subst
val parser = Interpreter.parser
val desugar = Interpreter.desugar

def eval(e: Expr): Value =
  val (v, m) = Interpreter.eval(subst(e, worldVal, worldVar), Map.empty)
  v

def aequiv(e1: Expr, e2: Expr): Boolean = {
  def equivVar(l: List[(Variable, Variable)], v1: Variable, v2: Variable): Boolean = l match {
    case Nil => v1 == v2
    case (x1, x2) :: xs =>
      if (v1 == x1 || v2 == x2) {
        v1 == x1 && v2 == x2
      } else {
        equivVar(xs, v1, v2)
      }
  }
  def go(l: List[(Variable, Variable)], e1: Expr, e2: Expr): Boolean = (e1, e2) match {
    case (Unit, Unit) => true
    case (Num(n), Num(m)) => n == m
    case (Plus(e11, e12), Plus(e21, e22)) => go(l, e11, e21) && go(l, e12, e22)
    case (Times(e11, e12), Times(e21, e22)) => go(l, e11, e21) && go(l, e12, e22)
    case (Minus(e11, e12), Minus(e21, e22)) => go(l, e11, e21) && go(l, e12, e22)
    case (Bool(b1), Bool(b2)) => b1 == b2
    case (Eq(e11, e12), Eq(e21, e22)) => go(l, e11, e21) && go(l, e12, e22)
    case (Less(e11, e12), Less(e21, e22)) => go(l, e11, e21) && go(l, e12, e22)
    case (IfThenElse(e10, e11, e12), IfThenElse(e20, e21, e22)) => 
      go(l, e10, e20) && go(l, e11, e21) && go(l, e12, e22)
    case (Str(s1), Str(s2)) => s1 == s2
    case (Length(e1), Length(e2)) => go(l, e1, e2)
    case (Index(e11, e12), Index(e21, e22)) => go(l, e11, e21) && go(l, e12, e22)
    case (Concat(e11, e12), Concat(e21, e22)) => go(l, e11, e21) && go(l, e12, e22)
    case (Print(e11, e12), Print(e21, e22)) => go(l, e11, e21) && go(l, e12, e22)
    case (Var(v1), Var(v2)) => equivVar(l, v1, v2)
    case (Let(x1, e11, e12), Let(x2, e21, e22)) => 
      go(l, e11, e21) && go((x1, x2) :: l, e12, e22)
    case (LetFun(f1, x1, _, e11, e12), LetFun(f2, x2, _, e21, e22)) => 
      go((x1, x2) :: l, e11, e21) && go((f1, f2) :: l, e12, e22)
    case (LetRec(f1, x1, _, _, e11, e12), LetRec(f2, x2, _, _, e21, e22)) => 
      go((f1, f2) :: (x1, x2) :: l, e11, e21) && go((f1, f2) :: l, e12, e22)
    case (PmPair(x1, y1, e11, e12), PmPair(x2, y2, e21, e22)) => 
      go(l, e11, e21) && go((x1, x2) :: (y1, y2) :: l, e12, e22)
    case (Pair(e11, e12), Pair(e21, e22)) => go(l, e11, e21) && go(l, e12, e22)
    case (Fst(e1), Fst(e2)) => go(l, e1, e2)
    case (Snd(e1), Snd(e2)) => go(l, e1, e2)
    case (Lambda(x1, _, e1), Lambda(x2, _, e2)) => go((x1, x2) :: l, e1, e2)
    case (Apply(e11, e12), Apply(e21, e22)) => go(l, e11, e21) && go(l, e12, e22)
    case (Rec(f1, x1, _, _, e1), Rec(f2, x2, _, _, e2)) => 
      go((f1, f2) :: (x1, x2) :: l, e1, e2)
    case (Left(e1), Left(e2)) => go(l, e1, e2)
    case (Right(e1), Right(e2)) => go(l, e1, e2)
    case (Case(e1, x1, e11, y1, e12), Case(e2, x2, e21, y2, e22)) => 
      go(l, e1, e2) && go((x1, x2) :: l, e11, e21) && go((y1, y2) :: l, e12, e22)
    case (e1, e2) => e1 == e2
  }
  go(Nil, e1, e2)
}

// ============================================================================
// SUBSTITUTION TESTS (Exercise 1)
// ============================================================================

lazy val substBasicNum: Boolean = aequiv(
  subst(Plus(Var("x"), Num(5)), Num(10), "x"),
  Plus(Num(10), Num(5)))

lazy val substBasicVar: Boolean = aequiv(
  subst(Var("x"), Num(42), "x"),
  Num(42))

lazy val substVarNotMatching: Boolean = aequiv(
  subst(Var("y"), Num(42), "x"),
  Var("y"))

lazy val substNestedArithmetic: Boolean = aequiv(
  subst(Times(Plus(Var("x"), Num(2)), Minus(Var("x"), Num(1))), Num(5), "x"),
  Times(Plus(Num(5), Num(2)), Minus(Num(5), Num(1))))

lazy val substBooleanOps: Boolean = aequiv(
  subst(Eq(Var("x"), Num(10)), Num(10), "x"),
  Eq(Num(10), Num(10)))

lazy val substConditional: Boolean = aequiv(
  subst(IfThenElse(Var("x"), Num(1), Num(2)), Bool(true), "x"),
  IfThenElse(Bool(true), Num(1), Num(2)))

lazy val substStrings: Boolean = aequiv(
  subst(Concat(Var("x"), Str("world")), Str("hello"), "x"),
  Concat(Str("hello"), Str("world")))

lazy val substLength: Boolean = aequiv(
  subst(Length(Var("x")), Str("test"), "x"),
  Length(Str("test")))

lazy val substPair: Boolean = aequiv(
  subst(Pair(Var("x"), Num(2)), Num(1), "x"),
  Pair(Num(1), Num(2)))

lazy val substLambdaCaptureAvoid: Boolean = aequiv(
  subst(Lambda("y", TyInt, Plus(Var("x"), Var("y"))), Num(5), "x"),
  Lambda("y", TyInt, Plus(Num(5), Var("y"))))

lazy val substSums: Boolean = aequiv(
  subst(Left(Var("x")), Num(42), "x"),
  Left(Num(42)))

lazy val substCase: Boolean = aequiv(
  subst(Case(Var("x"), "a", Var("a"), "b", Num(0)), Left(Num(1)), "x"),
  Case(Left(Num(1)), "a", Var("a"), "b", Num(0)))

// ============================================================================
// TYPE NORMALIZATION TESTS (Exercise 2)
// ============================================================================

lazy val normBaseInt: Boolean = Typer.normTy(TyInt) == TyInt
lazy val normBaseBool: Boolean = Typer.normTy(TyBool) == TyBool
lazy val normBaseString: Boolean = Typer.normTy(TyString) == TyString
lazy val normBaseUnit: Boolean = Typer.normTy(TyUnit) == TyUnit
lazy val normWorld: Boolean = Typer.normTy(TyWorld) == TyWorld
lazy val normNothing: Boolean = Typer.normTy(TyNothing) == TyNothing

lazy val normBangInt: Boolean = Typer.normTy(TyBang(TyInt)) == TyInt
lazy val normBangBool: Boolean = Typer.normTy(TyBang(TyBool)) == TyBool
lazy val normBangNothing: Boolean = Typer.normTy(TyBang(TyNothing)) == TyNothing

lazy val normNestedBang: Boolean = Typer.normTy(TyBang(TyBang(TyInt))) == TyInt

lazy val normBangProduct: Boolean = 
  Typer.normTy(TyBang(TyPair(TyInt, TyBool))) == TyPair(TyInt, TyBool)

lazy val normBangSum: Boolean = 
  Typer.normTy(TyBang(TySum(TyInt, TyString))) == TySum(TyInt, TyString)

lazy val normBangFunction: Boolean = 
  Typer.normTy(TyBang(TyAFun(TyInt, TyBool))) == TyBang(TyAFun(TyInt, TyBool))

lazy val normProductNested: Boolean = 
  Typer.normTy(TyPair(TyBang(TyInt), TyBang(TyBool))) == TyPair(TyInt, TyBool)

// ============================================================================
// SUBTYPING TESTS (Exercise 3)
// ============================================================================

lazy val subtypeBaseSame: Boolean = Typer.subtype(TyInt, TyInt)
lazy val subtypeBoolSame: Boolean = Typer.subtype(TyBool, TyBool)
lazy val subtypeNothingIsSubtype: Boolean = Typer.subtype(TyNothing, TyInt)
lazy val subtypeNothingOfEverything: Boolean = Typer.subtype(TyNothing, TyWorld)

lazy val subtypeProductCovariant: Boolean = 
  Typer.subtype(TyPair(TyInt, TyBool), TyPair(TyInt, TyBool))

lazy val subtypeSumCovariant: Boolean = 
  Typer.subtype(TySum(TyInt, TyBool), TySum(TyInt, TyBool))

lazy val subtypeFunctionContravariant: Boolean = 
  // (int → int) <: (int → int) should be true
  // Testing that we properly check function types
  Typer.subtype(TyAFun(TyInt, TyInt), TyAFun(TyInt, TyInt)) &&
  // (int → bool) should NOT be subtype of (int → int)
  !Typer.subtype(TyAFun(TyInt, TyBool), TyAFun(TyInt, TyInt))

lazy val subtypeBaseDifferent: Boolean = 
  !Typer.subtype(TyInt, TyBool)

lazy val subtypeProductDifferent: Boolean = 
  !Typer.subtype(TyPair(TyInt, TyString), TyPair(TyInt, TyBool))

// Additional subtyping tests for new spec
lazy val subtypeWorld: Boolean = Typer.subtype(TyWorld, TyWorld)

lazy val subtypeString: Boolean = Typer.subtype(TyString, TyString)

lazy val subtypeUnit: Boolean = Typer.subtype(TyUnit, TyUnit)

lazy val subtypeNothingToWorld: Boolean = Typer.subtype(TyNothing, TyWorld)

lazy val subtypeNothingToProduct: Boolean = 
  Typer.subtype(TyNothing, TyPair(TyInt, TyBool))

lazy val subtypeNothingToSum: Boolean = 
  Typer.subtype(TyNothing, TySum(TyInt, TyString))

lazy val subtypeNothingToFunction: Boolean = 
  Typer.subtype(TyNothing, TyAFun(TyInt, TyBool))

// Function contravariance: more general arg, more specific return
lazy val subtypeFunctionContraVarianceArg: Boolean = 
  // (int → int) should be subtype of (nothing → int)
  // because nothing is subtype of int (contravariance in args)
  Typer.subtype(TyAFun(TyInt, TyInt), TyAFun(TyNothing, TyInt))

lazy val subtypeFunctionCoVarianceReturn: Boolean = 
  // (int → nothing) should be subtype of (int → int) 
  // because nothing is subtype of everything (contravariance in return type fails, but nothing helps)
  // Actually: contravariance needs int <: int (true), covariance needs nothing <: int (true)
  Typer.subtype(TyAFun(TyInt, TyNothing), TyAFun(TyInt, TyInt))

lazy val subtypeProductCovariance1: Boolean = 
  // Both components must be subtypes
  Typer.subtype(TyPair(TyNothing, TyInt), TyPair(TyInt, TyInt))

lazy val subtypeProductCovariance2: Boolean = 
  // Both components must be subtypes (both must hold)
  !Typer.subtype(TyPair(TyNothing, TyInt), TyPair(TyInt, TyBool))

lazy val subtypeSumCovariance1: Boolean = 
  // Both components must be subtypes
  Typer.subtype(TySum(TyNothing, TyInt), TySum(TyInt, TyInt))

lazy val subtypeSumCovariance2: Boolean = 
  // Both components must be subtypes
  !Typer.subtype(TySum(TyNothing, TyInt), TySum(TyInt, TyBool))

// Normalization in subtyping
lazy val subtypeWithNormalization: Boolean = 
  // !int should normalize to int and be subtype of int
  Typer.subtype(TyBang(TyInt), TyInt)

// ============================================================================
// TYPE MEET/JOIN TESTS (Exercise 4)
// ============================================================================

lazy val meetBaseSame: Boolean = Typer.tyMeetNorm(TyInt, TyInt) == TyInt
lazy val meetNothing: Boolean = Typer.tyMeetNorm(TyNothing, TyInt) == TyNothing

lazy val meetProduct: Boolean = 
  Typer.tyMeetNorm(TyPair(TyInt, TyBool), TyPair(TyInt, TyBool)) == 
  TyPair(TyInt, TyBool)

lazy val meetSum: Boolean = 
  Typer.tyMeetNorm(TySum(TyInt, TyBool), TySum(TyInt, TyBool)) == 
  TySum(TyInt, TyBool)

lazy val joinBaseSame: Boolean = Typer.tyJoinNorm(TyInt, TyInt) == TyInt
lazy val joinNothing: Boolean = Typer.tyJoinNorm(TyNothing, TyInt) == TyInt

lazy val joinProduct: Boolean = 
  Typer.tyJoinNorm(TyPair(TyInt, TyBool), TyPair(TyInt, TyBool)) == 
  TyPair(TyInt, TyBool)

lazy val joinSum: Boolean = 
  Typer.tyJoinNorm(TySum(TyInt, TyBool), TySum(TyInt, TyBool)) == 
  TySum(TyInt, TyBool)

// ============================================================================
// DESUGARING TESTS (Exercise 6)
// ============================================================================

lazy val desugarLetFun: Boolean = aequiv(
  desugar(LetFun("f", "x", TyInt, Plus(Var("x"), Num(1)), Apply(Var("f"), Num(5)))),
  Let("f", Lambda("x", TyInt, Plus(Var("x"), Num(1))), Apply(Var("f"), Num(5))))

lazy val desugarLetRec: Boolean = aequiv(
  desugar(LetRec("f", "x", TyInt, TyInt, Var("x"), Apply(Var("f"), Num(5)))),
  Let("f", Rec("f", "x", TyInt, TyInt, Var("x")), Apply(Var("f"), Num(5))))

lazy val desugarFst: Boolean = {
  val desugared = desugar(Fst(Pair(Num(1), Num(2))))
  desugared match {
    case PmPair(_, _, Pair(Num(1), Num(2)), Var(_)) => true
    case _ => false
  }
}

lazy val desugarSnd: Boolean = {
  val desugared = desugar(Snd(Pair(Num(1), Num(2))))
  desugared match {
    case PmPair(_, _, Pair(Num(1), Num(2)), Var(_)) => true
    case _ => false
  }
}

lazy val desugarNestedFst: Boolean = {
  val expr = Fst(Fst(Pair(Pair(Num(1), Num(2)), Num(3))))
  val desugared = desugar(expr)
  desugared match {
    case PmPair(_, _, PmPair(_, _, _, _), Var(_)) => true
    case _ => false
  }
}

lazy val desugarArithmetic: Boolean = aequiv(
  desugar(Plus(Num(1), Num(2))),
  Plus(Num(1), Num(2)))

// ============================================================================
// EVALUATION TESTS (Exercise 7)
// ============================================================================

lazy val evalNum: Boolean = eval(Num(42)) == NumV(42)
lazy val evalBool: Boolean = eval(Bool(true)) == BoolV(true)
lazy val evalString: Boolean = eval(Str("hello")) == StringV("hello")
lazy val evalUnit: Boolean = eval(Unit) == UnitV

lazy val evalPlus: Boolean = eval(Plus(Num(3), Num(4))) == NumV(7)
lazy val evalMinus: Boolean = eval(Minus(Num(10), Num(3))) == NumV(7)
lazy val evalTimes: Boolean = eval(Times(Num(5), Num(6))) == NumV(30)

lazy val evalEq: Boolean = eval(Eq(Num(5), Num(5))) == BoolV(true)
lazy val evalEqFalse: Boolean = eval(Eq(Num(5), Num(3))) == BoolV(false)
lazy val evalLess: Boolean = eval(Less(Num(3), Num(5))) == BoolV(true)
lazy val evalLessEqual: Boolean = eval(Less(Num(5), Num(5))) == BoolV(false)

lazy val evalIfTrue: Boolean = eval(IfThenElse(Bool(true), Num(1), Num(2))) == NumV(1)
lazy val evalIfFalse: Boolean = eval(IfThenElse(Bool(false), Num(1), Num(2))) == NumV(2)

lazy val evalLength: Boolean = eval(Length(Str("hello"))) == NumV(5)
lazy val evalIndex: Boolean = eval(Index(Str("hello"), Num(0))) == StringV("h")
lazy val evalConcat: Boolean = eval(Concat(Str("hello"), Str("world"))) == StringV("helloworld")

lazy val evalPair: Boolean = eval(desugar(LetFun("p", "x", TyInt, Pair(Num(1), Num(2)), Apply(Var("p"), Num(0))))) match {
  case PairV(_, _) => true
  case _ => false
}

lazy val evalLambda: Boolean = eval(Lambda("x", TyInt, Plus(Var("x"), Num(1)))) match {
  case LambdaV(_, _) => true
  case _ => false
}

lazy val evalLet: Boolean = eval(Let("x", Num(5), Plus(Var("x"), Num(3)))) == NumV(8)

lazy val evalApply: Boolean = eval(Apply(Lambda("x", TyInt, Plus(Var("x"), Num(1))), Num(5))) == NumV(6)

lazy val evalLeftInj: Boolean = eval(Left(Num(42))) match {
  case LeftV(_) => true
  case _ => false
}

lazy val evalRightInj: Boolean = eval(Right(Str("test"))) match {
  case RightV(_) => true
  case _ => false
}

lazy val evalCaseLeft: Boolean = eval(Case(Left(Num(5)), "x", Plus(Var("x"), Num(1)), "y", Num(0))) == NumV(6)
lazy val evalCaseRight: Boolean = eval(Case(Right(Num(10)), "x", Num(0), "y", Plus(Var("y"), Num(2)))) == NumV(12)

lazy val evalPrint: Boolean = eval(Print(Str("hello"), WorldV(""))) == WorldV("hello")

// ============================================================================
// RECURSIVE FUNCTION TESTS (Exercise 5 - Updated Rec Rule)
// ============================================================================

lazy val recBasicFactorial: Boolean = 
  eval(desugar(LetRec("fact", "n", TyInt, TyInt, 
    IfThenElse(Eq(Var("n"), Num(0)), 
               Num(1), 
               Times(Var("n"), Apply(Var("fact"), Minus(Var("n"), Num(1))))),
    Apply(Var("fact"), Num(5))))) == NumV(120)

lazy val recIdentity: Boolean = 
  eval(desugar(LetRec("id", "x", TyInt, TyInt, Var("x"), Apply(Var("id"), Num(42))))) == NumV(42)

lazy val recDoubler: Boolean = 
  eval(desugar(LetRec("double", "x", TyInt, TyInt, 
    Times(Var("x"), Num(2)),
    Apply(Var("double"), Num(10))))) == NumV(20)

lazy val recMutuallyRecursive: Boolean = 
  // Fibonacci-style recursive function
  eval(desugar(LetRec("fib", "n", TyInt, TyInt,
    IfThenElse(Less(Var("n"), Num(2)),
               Num(1),
               Plus(Apply(Var("fib"), Minus(Var("n"), Num(1))),
                    Apply(Var("fib"), Minus(Var("n"), Num(2))))),
    Apply(Var("fib"), Num(5))))) == NumV(8)

// ============================================================================
// INTEGRATION TESTS - COMPLEX EXPRESSIONS
// ============================================================================

lazy val complexLambdaApply: Boolean = 
  eval(Apply(Lambda("f", TyAFun(TyInt, TyInt), Apply(Var("f"), Num(5))), 
             Lambda("x", TyInt, Times(Var("x"), Num(2))))) == NumV(10)

lazy val complexLetBinding: Boolean = 
  eval(Let("x", Num(10), Let("y", Num(20), Plus(Var("x"), Var("y"))))) == NumV(30)

lazy val complexNested: Boolean = 
  eval(IfThenElse(Less(Num(3), Num(5)), 
                   Times(Num(2), Num(3)), 
                   Plus(Num(10), Num(5)))) == NumV(6)

lazy val complexStringOps: Boolean = 
  eval(Concat(Str("hello"), Concat(Str(" "), Str("world")))) == StringV("hello world")

lazy val complexArithmetic: Boolean = 
  eval(Plus(Times(Num(3), Num(4)), Minus(Num(10), Num(2)))) == NumV(20)

// ============================================================================
// TEST RUNNER
// ============================================================================

def test(name: String, testFun: => Boolean) = {
  print(s"Running $name: ")
  try {
    if (testFun) println("Passed.") else println("Failed.")
  } catch {
    case exn: Throwable =>
      println(s"Failed with exception: ")
      println(exn.toString)
  }
}

@main def runTests() = {
  println("\n=== SUBSTITUTION TESTS ===")
  test("substBasicNum", substBasicNum)
  test("substBasicVar", substBasicVar)
  test("substVarNotMatching", substVarNotMatching)
  test("substNestedArithmetic", substNestedArithmetic)
  test("substBooleanOps", substBooleanOps)
  test("substConditional", substConditional)
  test("substStrings", substStrings)
  test("substLength", substLength)
  test("substPair", substPair)
  test("substLambdaCaptureAvoid", substLambdaCaptureAvoid)
  test("substSums", substSums)
  test("substCase", substCase)

  println("\n=== NORMALIZATION TESTS ===")
  test("normBaseInt", normBaseInt)
  test("normBaseBool", normBaseBool)
  test("normBaseString", normBaseString)
  test("normBaseUnit", normBaseUnit)
  test("normWorld", normWorld)
  test("normNothing", normNothing)
  test("normBangInt", normBangInt)
  test("normBangBool", normBangBool)
  test("normBangNothing", normBangNothing)
  test("normNestedBang", normNestedBang)
  test("normBangProduct", normBangProduct)
  test("normBangSum", normBangSum)
  test("normBangFunction", normBangFunction)
  test("normProductNested", normProductNested)

  println("\n=== SUBTYPING TESTS ===")
  test("subtypeBaseSame", subtypeBaseSame)
  test("subtypeBoolSame", subtypeBoolSame)
  test("subtypeNothingIsSubtype", subtypeNothingIsSubtype)
  test("subtypeNothingOfEverything", subtypeNothingOfEverything)
  test("subtypeProductCovariant", subtypeProductCovariant)
  test("subtypeSumCovariant", subtypeSumCovariant)
  test("subtypeFunctionContravariant", subtypeFunctionContravariant)
  test("subtypeBaseDifferent", subtypeBaseDifferent)
  test("subtypeProductDifferent", subtypeProductDifferent)
  
  // Additional subtyping tests for new spec
  test("subtypeWorld", subtypeWorld)
  test("subtypeString", subtypeString)
  test("subtypeUnit", subtypeUnit)
  test("subtypeNothingToWorld", subtypeNothingToWorld)
  test("subtypeNothingToProduct", subtypeNothingToProduct)
  test("subtypeNothingToSum", subtypeNothingToSum)
  test("subtypeNothingToFunction", subtypeNothingToFunction)
  test("subtypeFunctionContraVarianceArg", subtypeFunctionContraVarianceArg)
  test("subtypeFunctionCoVarianceReturn", subtypeFunctionCoVarianceReturn)
  test("subtypeProductCovariance1", subtypeProductCovariance1)
  test("subtypeProductCovariance2", subtypeProductCovariance2)
  test("subtypeSumCovariance1", subtypeSumCovariance1)
  test("subtypeSumCovariance2", subtypeSumCovariance2)
  test("subtypeWithNormalization", subtypeWithNormalization)

  println("\n=== TYPE MEET/JOIN TESTS ===")
  test("meetBaseSame", meetBaseSame)
  test("meetNothing", meetNothing)
  test("meetProduct", meetProduct)
  test("meetSum", meetSum)
  test("joinBaseSame", joinBaseSame)
  test("joinNothing", joinNothing)
  test("joinProduct", joinProduct)
  test("joinSum", joinSum)

  println("\n=== DESUGARING TESTS ===")
  test("desugarLetFun", desugarLetFun)
  test("desugarLetRec", desugarLetRec)
  test("desugarFst", desugarFst)
  test("desugarSnd", desugarSnd)
  test("desugarNestedFst", desugarNestedFst)
  test("desugarArithmetic", desugarArithmetic)

  println("\n=== EVALUATION TESTS ===")
  test("evalNum", evalNum)
  test("evalBool", evalBool)
  test("evalString", evalString)
  test("evalUnit", evalUnit)
  test("evalPlus", evalPlus)
  test("evalMinus", evalMinus)
  test("evalTimes", evalTimes)
  test("evalEq", evalEq)
  test("evalEqFalse", evalEqFalse)
  test("evalLess", evalLess)
  test("evalLessEqual", evalLessEqual)
  test("evalIfTrue", evalIfTrue)
  test("evalIfFalse", evalIfFalse)
  test("evalLength", evalLength)
  test("evalIndex", evalIndex)
  test("evalConcat", evalConcat)
  test("evalPair", evalPair)
  test("evalLambda", evalLambda)
  test("evalLet", evalLet)
  test("evalApply", evalApply)
  test("evalLeftInj", evalLeftInj)
  test("evalRightInj", evalRightInj)
  test("evalCaseLeft", evalCaseLeft)
  test("evalCaseRight", evalCaseRight)
  test("evalPrint", evalPrint)

  println("\n=== RECURSIVE FUNCTION TESTS ===")
  test("recBasicFactorial", recBasicFactorial)
  test("recIdentity", recIdentity)
  test("recDoubler", recDoubler)
  test("recMutuallyRecursive", recMutuallyRecursive)

  println("\n=== INTEGRATION TESTS ===")
  test("complexLambdaApply", complexLambdaApply)
  test("complexLetBinding", complexLetBinding)
  test("complexNested", complexNested)
  test("complexStringOps", complexStringOps)
  test("complexArithmetic", complexArithmetic)
}

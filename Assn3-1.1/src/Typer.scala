package Assign3.Typer

import Assign3.Syntax.Syntax._

object Typer {
  // ======================================================================
  // Part 1: Typechecking
  // ======================================================================

  val generator = SymGenerator()

  ////////////////////
  // EXERCISE 2     //
  ////////////////////



  def normTy(ty: Type): Type = ty match {
    // Base types and special types are already normalized
    case TyInt => TyInt
    case TyBool => TyBool
    case TyString => TyString
    case TyUnit => TyUnit
    case TyWorld => TyWorld
    case TyNothing => TyNothing
    
    // !B => B (remove bang from base types)
    case TyBang(TyInt) => TyInt
    case TyBang(TyBool) => TyBool
    case TyBang(TyString) => TyString
    case TyBang(TyUnit) => TyUnit
    case TyBang(TyWorld) => TyWorld
    
    // !nothing => nothing
    case TyBang(TyNothing) => TyNothing
    
    // !(τ₁ × τ₂) => !τ₁ × !τ₂
    case TyBang(TyPair(ty1, ty2)) => TyPair(normTy(TyBang(ty1)), normTy(TyBang(ty2)))
    
    // !(τ₁ + τ₂) => !τ₁ + !τ₂
    case TyBang(TySum(ty1, ty2)) => TySum(normTy(TyBang(ty1)), normTy(TyBang(ty2)))
    
    // !!!τ => !τ (remove duplicate bangs)
    case TyBang(TyBang(ty)) => normTy(TyBang(ty))
    
    // !(!τ₁ → τ₂) => !(τ₁ → τ₂) (already restricted function type)
    case TyBang(TyAFun(ty1, ty2)) => TyBang(TyAFun(normTy(ty1), normTy(ty2)))
    
    // Recursively normalize inside composite types
    case TyAFun(ty1, ty2) => TyAFun(normTy(ty1), normTy(ty2))
    case TyPair(ty1, ty2) => TyPair(normTy(ty1), normTy(ty2))
    case TySum(ty1, ty2) => TySum(normTy(ty1), normTy(ty2))
  }

  ////////////////////
  // EXERCISE 3     //
  ////////////////////

  def subtype(ty1: Type, ty2: Type): Boolean = {
    val ty1_norm = normTy(ty1)
    val ty2_norm = normTy(ty2)
    
    (ty1_norm, ty2_norm) match {
      // Base types: B ∈ {int, str, bool, unit}, B <: B (identity)
      case (TyInt, TyInt) => true
      case (TyBool, TyBool) => true
      case (TyString, TyString) => true
      case (TyUnit, TyUnit) => true
      
      // world <: world
      case (TyWorld, TyWorld) => true
      
      // nothing <: τ̂ (nothing is subtype of everything)
      case (TyNothing, _) => true
      
      // Products: covariant in both arguments
      // τ̂₁ <: τ̂₁' and τ̂₂ <: τ̂₂' => τ̂₁ × τ̂₂ <: τ̂₁' × τ̂₂'
      case (TyPair(t1_1, t1_2), TyPair(t2_1, t2_2)) =>
        subtype(t1_1, t2_1) && subtype(t1_2, t2_2)
      
      // Sums: covariant in both arguments
      // τ̂₁ <: τ̂₁' and τ̂₂ <: τ̂₂' => τ̂₁ + τ̂₂ <: τ̂₁' + τ̂₂'
      case (TySum(t1_1, t1_2), TySum(t2_1, t2_2)) =>
        subtype(t1_1, t2_1) && subtype(t1_2, t2_2)
      
      // Function types: contravariant in first arg, covariant in second
      // τ̂₂ <: τ̂₁ and τ̂₂ <: τ̂₂' => τ̂₁ -o τ̂₂ <: τ̂₁' -o τ̂₂'
      case (TyAFun(t1_1, t1_2), TyAFun(t2_1, t2_2)) =>
        subtype(t2_1, t1_1) && subtype(t1_2, t2_2)
      
      // Different base types or structures are not subtypes
      case _ => false
    }
  }


  ////////////////////
  // EXERCISE 3     //
  ////////////////////


  // The following functions should define meet and join as described in the
  // handout, only considering cases for normal forms.
  // The helper functions tyMeetNorm and tyJoinNorm call these
  // using normalization first, if needed.
  def tyMeet(ty1 : Type, ty2: Type): Type = (ty1, ty2) match {
    // Base types: meet with itself is itself
    case (TyInt, TyInt) => TyInt
    case (TyBool, TyBool) => TyBool
    case (TyString, TyString) => TyString
    case (TyUnit, TyUnit) => TyUnit
    case (TyWorld, TyWorld) => TyWorld
    
    // !τ ∧ !τ' = !(τ ∧ τ')
    case (TyBang(t1), TyBang(t2)) => TyBang(tyMeet(t1, t2))
    
    // (τ₁ × τ₂) ∧ (τ₁' × τ₂') = (τ₁ ∧ τ₁') × (τ₂ ∧ τ₂')
    case (TyPair(t1_1, t1_2), TyPair(t2_1, t2_2)) =>
      TyPair(tyMeet(t1_1, t2_1), tyMeet(t1_2, t2_2))
    
    // (τ₁ + τ₂) ∧ (τ₁' + τ₂') = (τ₁ ∧ τ₁') + (τ₂ ∧ τ₂')
    case (TySum(t1_1, t1_2), TySum(t2_1, t2_2)) =>
      TySum(tyMeet(t1_1, t2_1), tyMeet(t1_2, t2_2))
    
    // (τ₁ → τ₂) ∧ (τ₁' → τ₂') = (τ₁ ∨ τ₁') → (τ₂ ∧ τ₂')
    // Note: contravariant in first arg, so we use join for arguments
    case (TyAFun(t1_1, t1_2), TyAFun(t2_1, t2_2)) =>
      TyAFun(tyJoin(t1_1, t2_1), tyMeet(t1_2, t2_2))
    
    // !τ ∧ τ' = τ ∧ τ' (remove bang)
    case (TyBang(t1), t2) => tyMeet(t1, t2)
    case (t1, TyBang(t2)) => tyMeet(t1, t2)
    
    // nothing ∧ τ = τ ∧ nothing = nothing
    case (TyNothing, _) => TyNothing
    case (_, TyNothing) => TyNothing
    
    // Different types: error or return nothing
    case _ => sys.error(s"Cannot meet incompatible types: $ty1 and $ty2")
  }

  def tyJoin(ty1 : Type, ty2: Type): Type = (ty1, ty2) match {
    // Base types: join with itself is itself
    case (TyInt, TyInt) => TyInt
    case (TyBool, TyBool) => TyBool
    case (TyString, TyString) => TyString
    case (TyUnit, TyUnit) => TyUnit
    case (TyWorld, TyWorld) => TyWorld
    
    // !τ ∨ !τ' = !(τ ∨ τ')
    case (TyBang(t1), TyBang(t2)) => TyBang(tyJoin(t1, t2))
    
    // (τ₁ × τ₂) ∨ (τ₁' × τ₂') = (τ₁ ∨ τ₁') × (τ₂ ∨ τ₂')
    case (TyPair(t1_1, t1_2), TyPair(t2_1, t2_2)) =>
      TyPair(tyJoin(t1_1, t2_1), tyJoin(t1_2, t2_2))
    
    // (τ₁ + τ₂) ∨ (τ₁' + τ₂') = (τ₁ ∨ τ₁') + (τ₂ ∨ τ₂')
    case (TySum(t1_1, t1_2), TySum(t2_1, t2_2)) =>
      TySum(tyJoin(t1_1, t2_1), tyJoin(t1_2, t2_2))
    
    // (τ₁ → τ₂) ∨ (τ₁' → τ₂') = (τ₁ ∧ τ₁') → (τ₂ ∨ τ₂')
    // Note: contravariant in first arg, so we use meet for arguments
    case (TyAFun(t1_1, t1_2), TyAFun(t2_1, t2_2)) =>
      TyAFun(tyMeet(t1_1, t2_1), tyJoin(t1_2, t2_2))
    
    // nothing ∨ τ = τ ∨ nothing = τ
    case (TyNothing, t) => t
    case (t, TyNothing) => t
    
    // Different types: error
    case _ => sys.error(s"Cannot join incompatible types: $ty1 and $ty2")
  }


  def tyMeetNorm(ty1 : Type, ty2: Type): Type =
    tyMeet (normTy(ty1), normTy(ty2))
  def tyJoinNorm(ty1 : Type, ty2: Type): Type =
    tyJoin (normTy(ty1), normTy(ty2))
  
  def isEqType(ty: Type): Boolean = ty match {
    case TyUnit | TyInt | TyString | TyBool => true
    case _ => false
  }
  
  def tyIsUnrestricted(ty : Type) : Boolean = subtype(ty, TyBang(ty))
  def tyIsRestricted(ty : Type) : Boolean = ! tyIsUnrestricted(ty)
  def envIsUnrestricted(env : Env) : Boolean = env.forall((_,ty) => tyIsUnrestricted(ty))
  def envIsRestricted(env : Env) : Boolean = ! envIsUnrestricted(env)
  def envIntersect(ctx1 : Env, ctx2 : Env) : Env = 
    ctx1.keySet.intersect(ctx2.keySet).map(k => k -> ctx1(k)).toMap

  ////////////////////
  // EXERCISE 5     //
  ////////////////////

  // checking mode
  def tyCheck(ctx1: Env, e: Expr, ty1: Type): Env = {
    val (ctx2, ty2) = tyInfer(ctx1, e)
    if (subtype(ty2, ty1)) {
      ctx2
    } else {
      sys.error(s"Type mismatch: inferred $ty2 but expected $ty1")
    }
  }

  
  // inference mode
  def tyInfer(ctx: Env, e: Expr): (Env, Type) = e match {
    // Values
    case v:Value => sys.error("tyInfer: values should not appear at this stage")
    
    // Unit
    case Unit => (ctx, TyUnit)
    
    // Numbers
    case Num(_) => (ctx, TyInt)
    
    // Booleans
    case Bool(_) => (ctx, TyBool)
    
    // Strings
    case Str(_) => (ctx, TyString)
    
    // Arithmetic
    case Plus(e1, e2) => {
      val ctx1 = tyCheck(ctx, e1, TyInt)
      val ctx2 = tyCheck(ctx1, e2, TyInt)
      (ctx2, TyInt)
    }
    case Minus(e1, e2) => {
      val ctx1 = tyCheck(ctx, e1, TyInt)
      val ctx2 = tyCheck(ctx1, e2, TyInt)
      (ctx2, TyInt)
    }
    case Times(e1, e2) => {
      val ctx1 = tyCheck(ctx, e1, TyInt)
      val ctx2 = tyCheck(ctx1, e2, TyInt)
      (ctx2, TyInt)
    }
    
    // Comparisons
    case Eq(e1, e2) => {
      val (ctx1, ty1) = tyInfer(ctx, e1)
      val ctx2 = tyCheck(ctx1, e2, ty1)
      if (isEqType(ty1)) {
        (ctx2, TyBool)
      } else {
        sys.error(s"Cannot compare values of type $ty1")
      }
    }
    case Less(e1, e2) => {
      val ctx1 = tyCheck(ctx, e1, TyInt)
      val ctx2 = tyCheck(ctx1, e2, TyInt)
      (ctx2, TyBool)
    }
    
    // Conditionals
    case IfThenElse(cond, e1, e2) => {
      val ctx_cond = tyCheck(ctx, cond, TyBool)
      val (ctx1, ty1) = tyInfer(ctx_cond, e1)
      val (ctx2, ty2) = tyInfer(ctx_cond, e2)
      val ty = tyJoinNorm(ty1, ty2)
      val ctx_result = envIntersect(ctx1, ctx2)
      (ctx_result, ty)
    }
    
    // String operations
    case Length(e0) => {
      val ctx1 = tyCheck(ctx, e0, TyString)
      (ctx1, TyInt)
    }
    case Index(e1, e2) => {
      val ctx1 = tyCheck(ctx, e1, TyString)
      val ctx2 = tyCheck(ctx1, e2, TyInt)
      (ctx2, TyString)
    }
    case Concat(e1, e2) => {
      val ctx1 = tyCheck(ctx, e1, TyString)
      val ctx2 = tyCheck(ctx1, e2, TyString)
      (ctx2, TyString)
    }
    
    // Print
    case Print(e1, e2) => {
      val ctx1 = tyCheck(ctx, e1, TyString)
      val ctx2 = tyCheck(ctx1, e2, TyWorld)
      (ctx2, TyWorld)
    }
    
    // Variables
    case Var(x) => {
      if (ctx.contains(x)) {
        val ty = ctx(x)
        val ctx_out = if (tyIsRestricted(ty)) {
          ctx - x
        } else {
          ctx
        }
        (ctx_out, ty)
      } else {
        sys.error(s"Unbound variable: $x")
      }
    }
    
    // Locations
    case Loc(l) => sys.error("Locations should not appear in tyInfer")
    
    // Let bindings
    case Let(x, e1, e2) => {
      val (ctx1, ty1) = tyInfer(ctx, e1)
      val ctx1_with_x = ctx1 + (x -> ty1)
      val (ctx2, ty2) = tyInfer(ctx1_with_x, e2)
      val ctx_result = if (tyIsRestricted(ty1)) {
        ctx2
      } else {
        ctx2 + (x -> ty1)
      }
      (ctx_result, ty2)
    }
    
    // Pairs
    case Pair(e1, e2) => {
      val (ctx1, ty1) = tyInfer(ctx, e1)
      val (ctx2, ty2) = tyInfer(ctx1, e2)
      (ctx2, TyPair(ty1, ty2))
    }
    
    // Pattern matching on pairs
    case PmPair(x, y, e1, e2) => {
      val (ctx1, ty) = tyInfer(ctx, e1)
      ty match {
        case TyPair(ty1, ty2) => {
          val ctx1_xy = ctx1 + (x -> ty1) + (y -> ty2)
          val (ctx2, ty_result) = tyInfer(ctx1_xy, e2)
          // Remove x and y from result if they were restricted
          val ctx_result = if (tyIsRestricted(ty1)) ctx2 - x else ctx2
          val ctx_result2 = if (tyIsRestricted(ty2)) ctx_result - y else ctx_result
          (ctx_result2, ty_result)
        }
        case _ => sys.error(s"Pattern match on non-pair type: $ty")
      }
    }
    
    // Lambda
    case Lambda(x, ty, e0) => {
      val ctx_x = ctx + (x -> ty)
      val (ctx1, ty_body) = tyInfer(ctx_x, e0)
      val fun_ty = TyAFun(ty, ty_body)
      // Check if function refers to restricted variables
      if (envIsRestricted(ctx1 - x)) {
        (ctx, TyBang(fun_ty))
      } else {
        (ctx, fun_ty)
      }
    }
    
    // Application
    case Apply(e1, e2) => {
      val (ctx1, ty1) = tyInfer(ctx, e1)
      ty1 match {
        case TyAFun(ty_arg, ty_result) => {
          val ctx2 = tyCheck(ctx1, e2, ty_arg)
          (ctx2, ty_result)
        }
        case TyBang(TyAFun(ty_arg, ty_result)) => {
          val ctx2 = tyCheck(ctx1, e2, ty_arg)
          (ctx2, ty_result)
        }
        case _ => sys.error(s"Application of non-function type: $ty1")
      }
    }
    
    // Recursive functions
    case Rec(f, x, ty1, ty2, e0) => {
      val ctx_fx = ctx + (f -> TyBang(TyAFun(ty1, ty2))) + (x -> ty1)
      val (ctx1, ty_body) = tyInfer(ctx_fx, e0)
      // Check that body type is subtype of declared return type
      if (subtype(ty_body, ty2)) {
        // Check that the difference Γ₁ - Γ is unrestricted (vars consumed only from initial context are unrestricted)
        val diff = ctx1.keySet.diff(ctx.keySet).map(k => k -> ctx1(k)).toMap
        if (envIsUnrestricted(diff)) {
          (ctx, TyBang(TyAFun(ty1, ty2)))
        } else {
          sys.error(s"Recursive function uses restricted variables from outer scope")
        }
      } else {
        sys.error(s"Recursive function body type $ty_body does not match declared type $ty2")
      }
    }
    
    // Sums
    case Left(e0) => {
      val (ctx1, ty1) = tyInfer(ctx, e0)
      (ctx1, TySum(ty1, TyNothing))
    }
    case Right(e0) => {
      val (ctx1, ty1) = tyInfer(ctx, e0)
      (ctx1, TySum(TyNothing, ty1))
    }
    
    // Case expressions
    case Case(e0, x1, e1, x2, e2) => {
      val (ctx0, ty0) = tyInfer(ctx, e0)
      ty0 match {
        case TySum(ty1, ty2) => {
          // Left branch
          val ctx0_x1 = ctx0 + (x1 -> ty1)
          val (ctx1, ty_e1) = tyInfer(ctx0_x1, e1)
          // Right branch
          val ctx0_x2 = ctx0 + (x2 -> ty2)
          val (ctx2, ty_e2) = tyInfer(ctx0_x2, e2)
          // Join result types and intersect contexts
          val ty_result = tyJoinNorm(ty_e1, ty_e2)
          val ctx_result = envIntersect(ctx1, ctx2)
          (ctx_result, ty_result)
        }
        case _ => sys.error(s"Case on non-sum type: $ty0")
      }
    }
    
    // Syntactic sugar - desugar and recurse
    case LetFun(f, x, ty, e1, e2) => {
      val desugared = Let(f, Lambda(x, ty, e1), e2)
      tyInfer(ctx, desugared)
    }
    case LetRec(f, x, ty1, ty2, e1, e2) => {
      val desugared = Let(f, Rec(f, x, ty1, ty2, e1), e2)
      tyInfer(ctx, desugared)
    }
    case Fst(e0) => {
      val x = generator.freshVar()
      val y = generator.freshVar()
      val desugared = PmPair(x, y, e0, Var(x))
      tyInfer(ctx, desugared)
    }
    case Snd(e0) => {
      val x = generator.freshVar()
      val y = generator.freshVar()
      val desugared = PmPair(x, y, e0, Var(y))
      tyInfer(ctx, desugared)
    }
  }
}

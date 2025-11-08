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



  def normTy(ty: Type): Type = 
    // BEGIN ANSWER
    sys.error("todo")
    // END ANSWER

  ////////////////////
  // EXERCISE 3     //
  ////////////////////

  def subtype(ty1: Type, ty2: Type): Boolean =
    // BEGIN ANSWER 
    sys.error("todo")
    // END ANSWER


  ////////////////////
  // EXERCISE 3     //
  ////////////////////


  // The following functions should define meet and join as described in the
  // handout, only considering cases for normal forms.
  // The helper functions tyMeetNorm and tyJoinNorm call these
  // using normalization first, if needed.
  def tyMeet(ty1 : Type, ty2: Type): Type = (ty1, ty2) match {
    // BEGIN ANSWER
    case _ => sys.error("todo")
    // END ANSWER
  }

  def tyJoin(ty1 : Type, ty2: Type): Type = (ty1, ty2) match {
    // BEGIN ANSWER
    case _ => sys.error("todo")
    // END ANSWER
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
  def tyCheck(ctx1: Env, e: Expr, ty1: Type): Env =
    // BEGIN ANSWER
    sys.error("todo")
    // END ANSWER

  
  // inference mode
  def tyInfer(ctx: Env, e: Expr): (Env, Type) = e match {
    // Values
    case v:Value => sys.error("tyInfer: values should not appear at this stage")
    // BEGIN ANSWER
    case _ => sys.error("todo")
    // END ANSWER
  }
}

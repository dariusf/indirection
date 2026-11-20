import Indirection.ProgramLogic.HeapLang.Notation
import Indirection.ProgramLogic.HeapLang.PureStep
import Sep.FrameInference
import Autosubst2.Asimpl

namespace Indirection

open scoped Classical

@[simp] theorem int_negSucc_zero : Int.negSucc 0 = (-1 : ℤ) := rfl

@[simp] theorem ren_loc (ξ : Nat → Nat) (l : Loc) :
    Lang.Val.U.ren ξ (.loc l) = .loc l := rfl
@[simp] theorem ren_int (ξ : Nat → Nat) (n : ℤ) :
    Lang.Val.U.ren ξ (.int n) = .int n := rfl
@[simp] theorem ren_unit (ξ : Nat → Nat) :
    Lang.Val.U.ren ξ .unit = .unit := rfl

/-! # norm_subst -/

syntax "norm_subst" : tactic

macro_rules
  | `(tactic| norm_subst) =>
    `(tactic|
      (try simp only [Indirection.recUnfold]);
      (repeat (first
        | (conv in (Expr.subst0 _ _) => reduce)
        | (conv in (Lang.Expr.U.subst _ _) => reduce)));
      (try simp only [Int.ofNat_one, Int.ofNat_zero, Int.ofNat_eq_natCast, Nat.cast_ofNat,
        Indirection.int_negSucc_zero, Indirection.ren_loc,
        Indirection.ren_int, Indirection.ren_unit,
        Indirection.Lang.Val.U.subst_shift_red, Indirection.Lang.Expr.U.subst_shift_red,
        Indirection.LangNotation.ofNat_expr, Indirection.LangNotation.zero_expr,
        Indirection.LangNotation.one_expr, Indirection.LangNotation.ofNat_val,
        Indirection.LangNotation.zero_val, Indirection.LangNotation.one_val]))

/-! # hoare_pure: one det pure step -/

syntax "hoare_pure" : tactic

macro_rules
  | `(tactic| hoare_pure) =>
    `(tactic|
      (apply hoare_pure_step
       · rfl
       · exact fun σ => Indirection.Language.PureCtx.step (Expr := Expr) σ
       · exact fun σ e' σ' fs h => Indirection.Language.PureCtx.det (Expr := Expr) σ e' σ' fs h))

/-! # hoare_pures -/

syntax "hoare_pures" : tactic

macro_rules
  | `(tactic| hoare_pures) =>
    `(tactic| norm_subst; (repeat (hoare_pure; norm_subst)))

/-! # hoare_frame -/

namespace HoareApply

open Lean Meta Elab Tactic
open Sep.Xsimpl

/-- `hoare_frame spec` applies the triple `spec` to a triple goal whose
precondition holds more than `spec` needs, inferring the frame. e.g. `hoare_frame hoare_load`. -/
elab "hoare_frame " s:term : tactic => withMainContext do
  evalTactic (← `(tactic| apply Wp.hoare_ramified))
  let gs0 ← getUnsolvedGoals
  let isSpec (g : MVarId) : TacticM Bool := do
    let ty ← instantiateMVars (← g.getType)
    return ty.getAppFn.isConstOf ``Indirection.entails &&
      ty.appArg!.getAppFn.isConstOf ``Indirection.Wp.hoare
  let some specG ← gs0.findM? isSpec
    | throwError "hoare_frame: no specification goal"
  setGoals [specG]
  withTransparency .all <| evalTactic (← `(tactic| apply $s))
  let specGs ← getUnsolvedGoals
  setGoals ((gs0.filter (· != specG)) ++ specGs)
  let gs ← getUnsolvedGoals
  let mut hpre : Option MVarId := none
  let mut others : List MVarId := []
  for g in gs do
    let ty ← instantiateMVars (← g.getType)
    if hpre.isNone && ty.getAppFn.isConstOf ``Indirection.entails then hpre := some g
    else others := others ++ [g]
  let some hpreG := hpre | throwError "hoare_frame: no precondition goal"
  let left ← inferFrame hpreG -- Sep reliance
  unless left.isEmpty do
    throwError "hoare_frame: frame inference left {left.length} goal(s)"
  setGoals (← others.filterM (fun g => return !(← g.isAssigned)))

end HoareApply

namespace HoareStep

open Lean Meta Elab Tactic

private def program (g : MVarId) : MetaM Lean.Expr := do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.getAppFn.isConstOf ``Indirection.entails && ty.getAppNumArgs ≥ 2 do
    throwError "hoare_step: the goal is not a triple"
  let rhs := ty.appArg!.consumeMData
  let m := rhs.getAppNumArgs
  unless rhs.getAppFn.isConstOf ``Indirection.Wp.hoare && m ≥ 4 do
    throwError "hoare_step: the goal is not a triple"
  return rhs.getAppArgs[m - 3]!

private def isVal (e : Lean.Expr) : MetaM Bool := do
  return (← whnfR e).isAppOf ``Indirection.Lang.Expr.U.val

private partial def focus (e : Lean.Expr) : MetaM (List (Name × Nat) × String) := do
  let e ← whnfR e
  let some c := e.getAppFn.constName?
    | throwError "hoare_step: the program is not a constructor application{indentExpr e}"
  unless c.getPrefix == ``Indirection.Lang.Expr.U do
    throwError "hoare_step: the program is not a constructor application{indentExpr e}"
  let a := e.getAppArgs
  let head := c.getString!
  let under (frame : String) (n : Nat) (hole : Lean.Expr) := do
    let (fs, r) ← focus hole
    return ((``Indirection.Frame ++ Name.mkSimple frame, n) :: fs, r)
  let binary (l r : String) := do
    if !(← isVal a[0]!) then under l 1 a[0]!
    else if !(← isVal a[1]!) then under r 1 a[1]!
    else return ([], head)
  let unary (k : String) := do
    if !(← isVal a[0]!) then under k 0 a[0]! else return ([], head)
  match head with
  | "app" => binary "appL" "appR"
  | "add" => binary "addL" "addR"
  | "mul" => binary "mulL" "mulR"
  | "le" => binary "leL" "leR"
  | "eq" => binary "eqL" "eqR"
  | "store" => binary "storeL" "storeR"
  | "faa" => binary "faaL" "faaR"
  | "pair" => binary "pairL" "pairR"
  | "ref" => unary "refK"
  | "load" => unary "loadK"
  | "fst" => unary "fstK"
  | "snd" => unary "sndK"
  | "inj1" => unary "inj1K"
  | "inj2" => unary "inj2K"
  | "letin" => if !(← isVal a[0]!) then under "letK" 1 a[0]! else return ([], head)
  | "ifz" => if !(← isVal a[0]!) then under "ifzK" 2 a[0]! else return ([], head)
  | "case" => if !(← isVal a[0]!) then under "caseK" 2 a[0]! else return ([], head)
  | "cas" =>
    if !(← isVal a[0]!) then under "casL" 2 a[0]!
    else if !(← isVal a[1]!) then under "casM" 2 a[1]!
    else if !(← isVal a[2]!) then under "casR" 2 a[2]!
    else return ([], head)
  | _ => return ([], head)

private def specOf : String → Option Name
  | "load" => some ``Indirection.hoare_load
  | "store" => some ``Indirection.hoare_store
  | "faa" => some ``Indirection.hoare_faa
  | "ref" => some ``Indirection.hoare_ref
  | "cas" => some ``Indirection.hoare_cas
  | _ => none

open scoped SepLogic in

/-- `hoare_step` performs one step of symbolic execution on a triple goal.

A pure step is taken with `hoare_pure`. Otherwise the next redex in evaluation
position must be `load`, `store`, `faa`, `ref` or `cas`. Its rule is applied
with `hoare_frame`.

Fails on anything else, such as a call or `fork`. -/
elab "hoare_step" : tactic => withMainContext do
  discard <| program (← getMainGoal)
  evalTactic (← `(tactic| norm_subst))
  if ← tryTactic (withoutRecover (evalTactic (← `(tactic| (hoare_pure; norm_subst))))) then return
  let (frames, head) ← focus (← program (← getMainGoal))
  let some spec := specOf head
    | throwError "hoare_step: no rule for `{head}`"
  let spec := mkIdent spec
  let frame (p : Name × Nat) : TacticM Term := do
    let holes : Array Term := Array.replicate p.2 (← `(_))
    if holes.isEmpty then `($(mkIdent p.1)) else `($(mkIdent p.1) $holes*)
  match frames with
  | [] => evalTactic (← `(tactic| hoare_frame $spec))
  | f :: fs =>
    let f ← frame f
    let fs ← fs.toArray.mapM frame
    evalTactic (← `(tactic|
      (apply Indirection.hoare_bind_ctxs (F := $f) (Fs := [$fs,*])
       case h1 => hoare_frame $spec; intro v; exact Indirection.entails_refl
       case' h2 =>
         intro r
         simp only [Indirection.Frame.fills, List.foldr, Indirection.Frame.fill]
         first
           | (sl_pull ⌜_⌝ (occs := 1); apply Indirection.hoare_pure_sep_l; intro h; subst h)
           | skip
         norm_subst)))

macro "hoare_steps" : tactic => `(tactic| repeat hoare_step)

end HoareStep

end Indirection

import Indirection.ProgramLogic.HeapLang.Rules
import Indirection.ProgramLogic.HeapLang.Tactics

open scoped Indirection.LangNotation SepNotation

namespace Indirection
open Generic

local notation "wp" => (Indirection.wp (Expr := Expr))

set_option linter.unusedSectionVars false

namespace HoareProto

section Rules

open scoped Classical

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]
variable [InG M InvF] [InG M RegF] [InG M MaskF] [InG M (HeapF Val)]
variable {E E1 E2 : Mask}

theorem ent_pre {P1 P2 Q : HPred M}
    (hpre : P2 ⊢ P1)
    (hcont : P1 ⊢ Q) :
    P2 ⊢ Q :=
  hpre.trans hcont

theorem ent_or {A B F Q : HPred M}
    (hA : A ∗ F ⊢ Q)
    (hB : B ∗ F ⊢ Q) :
    (A ∨ₕ B) ∗ F ⊢ Q := by
  rw [sepConj_or_r]
  exact HPred.or_elim hA hB

theorem upd_intro {P Q : HPred M}
    (hcont : P ⊢ Q) :
    P ⊢ |={E}=> Q :=
  hcont.trans fupd_intro

theorem upd_fupd {P P1 P2 F Q : HPred M}
    (hu : P1 ⊢ |={E1}=> P2)
    (hpre : P ⊢ P1 ∗ F)
    (hcont : P2 ∗ F ⊢ |={E1,E2}=> Q) :
    P ⊢ |={E1,E2}=> Q :=
  hpre.trans ((sepConj_mono_l hu).trans
    (fupd_frame_r.trans ((fupd_mono hcont).trans fupd_trans)))

theorem upd_bupd {P P1 P2 F Q : HPred M}
    (hu : P1 ⊢ |==> P2)
    (hpre : P ⊢ P1 ∗ F)
    (hcont : P2 ∗ F ⊢ |={E1,E2}=> Q) :
    P ⊢ |={E1,E2}=> Q :=
  upd_fupd (hu.trans bupd_fupd) hpre hcont

theorem upd_ent {P P1 P2 F Q : HPred M}
    (hu : P1 ⊢ P2)
    (hpre : P ⊢ P1 ∗ F)
    (hcont : P2 ∗ F ⊢ Q) :
    P ⊢ Q :=
  hpre.trans ((sepConj_mono_l hu).trans hcont)

theorem upd_timeless {P F Q : HPred M} [Timeless P]
    (hcont : P ∗ F ⊢ |={E1,E2}=> Q) :
    (▷ P) ∗ F ⊢ |={E1,E2}=> Q :=
  upd_fupd fupd_timeless entails_refl hcont

theorem upd_strip_fupd {P F Q : HPred M}
    (hcont : P ∗ F ⊢ |={E1,E2}=> Q) :
    (|={E1}=> P) ∗ F ⊢ |={E1,E2}=> Q :=
  upd_fupd entails_refl entails_refl hcont

theorem upd_strip_bupd {P F Q : HPred M}
    (hcont : P ∗ F ⊢ |={E1,E2}=> Q) :
    (|==> P) ∗ F ⊢ |={E1,E2}=> Q :=
  upd_bupd entails_refl entails_refl hcont

theorem upd_cont {P I F : HPred M} {e : Expr} {Q : Val → HPred M}
    (hpre : P ⊢ I ∗ F)
    (hcont : ⊢ hoare F e Q E) :
    P ⊢ |={E2}=> (I ∗ wp true E e Q) :=
  (hpre.trans (sepConj_mono_r (wp_of_hoare hcont))).trans fupd_intro

theorem hoare_pre_of {P1 P2 : HPred M} {e : Expr} {Q : Val → HPred M}
    (hpre : P2 ⊢ P1)
    (hcont : ⊢ hoare P1 e Q E) :
    ⊢ hoare P2 e Q E :=
  hcont.trans (hoare_pre hpre)

theorem hoare_ex_frame {A : Type} {f : A → HPred M} {F : HPred M} {e : Expr}
    {Q : Val → HPred M}
    (hcont : ∀ x, ⊢ hoare (f x ∗ F) e Q E) :
    ⊢ hoare ((∃ₛ x, f x) ∗ F) e Q E := by
  rw [sepConj_ex_r]
  exact hoare_ex hcont

theorem hoare_or_frame {A B F : HPred M} {e : Expr} {Q : Val → HPred M}
    (hA : ⊢ hoare (A ∗ F) e Q E)
    (hB : ⊢ hoare (B ∗ F) e Q E) :
    ⊢ hoare ((A ∨ₕ B) ∗ F) e Q E := by
  rw [sepConj_or_r]
  exact hoare_or hA hB

theorem hoare_timeless {P F : HPred M} {e : Expr} {Q : Val → HPred M} [Timeless P]
    (hcont : ⊢ hoare (P ∗ F) e Q E) :
    ⊢ hoare ((▷ P) ∗ F) e Q E :=
  hcont.trans hoare_pre_later_l

theorem hoare_val_upd {P : HPred M} {v : Val} {Q : Val → HPred M}
    (hcont : P ⊢ |={E}=> (Q v)) :
    ⊢ hoare P (.val v) Q E :=
  hoare_of_wp (hcont.trans wp_val_fupd)

theorem hoare_upd_fupd {P P1 P2 F : HPred M} {e : Expr} {Q : Val → HPred M}
    (hu : P1 ⊢ |={E}=> P2)
    (hpre : P ⊢ P1 ∗ F)
    (hcont : ⊢ hoare (P2 ∗ F) e Q E) :
    ⊢ hoare P e Q E :=
  hcont.trans (Wp.hoare_fupd_conseq
    (hpre.trans ((sepConj_mono_l hu).trans fupd_frame_r)) (fun _ => fupd_intro))

theorem hoare_upd_bupd {P P1 P2 F : HPred M} {e : Expr} {Q : Val → HPred M}
    (hu : P1 ⊢ |==> P2)
    (hpre : P ⊢ P1 ∗ F)
    (hcont : ⊢ hoare (P2 ∗ F) e Q E) :
    ⊢ hoare P e Q E :=
  hoare_upd_fupd (hu.trans bupd_fupd) hpre hcont

theorem hoare_upd_ent {P P1 P2 F : HPred M} {e : Expr} {Q : Val → HPred M}
    (hu : P1 ⊢ P2)
    (hpre : P ⊢ P1 ∗ F)
    (hcont : ⊢ hoare (P2 ∗ F) e Q E) :
    ⊢ hoare P e Q E :=
  hoare_upd_fupd (hu.trans fupd_intro) hpre hcont

theorem hoare_strip_fupd {P F : HPred M} {e : Expr} {Q : Val → HPred M}
    (hcont : ⊢ hoare (P ∗ F) e Q E) :
    ⊢ hoare ((|={E}=> P) ∗ F) e Q E :=
  hoare_upd_fupd entails_refl entails_refl hcont

theorem hoare_strip_bupd {P F : HPred M} {e : Expr} {Q : Val → HPred M}
    (hcont : ⊢ hoare (P ∗ F) e Q E) :
    ⊢ hoare ((|==> P) ∗ F) e Q E :=
  hoare_upd_bupd entails_refl entails_refl hcont

theorem hoare_spec_last {P P1 F : HPred M} {e : Expr} {Q1 Q : Val → HPred M}
    (hspec : ⊢ hoare P1 e Q1 E)
    (hpre : P ⊢ P1 ∗ F)
    (hcont : ∀ v, (Q1 v ∗ F) ⊢ |={E}=> (Q v)) :
    ⊢ hoare P e Q E :=
  hoare_ramified_fupd hspec hpre hcont

theorem hoare_spec_last_later {P P1 L F : HPred M} {e : Expr} {Q1 Q : Val → HPred M}
    (hnv : Expr.toVal e = none)
    (hspec : ⊢ hoare P1 e Q1 E)
    (hpre : P ⊢ P1 ∗ ((▷ L) ∗ F))
    (hcont : ∀ v, (Q1 v ∗ (L ∗ F)) ⊢ |={E}=> (Q v)) :
    ⊢ hoare P e Q E :=
  hoare_ramified_fupd (hspec.trans (hoare_frame_step (R := L) hnv))
    (hpre.trans (entails_of_eq (by sep_ac)))
    (fun v => (entails_of_eq (by sep_ac)).trans (hcont v))

theorem hoare_spec_bind {P P1 F : HPred M} {e : Expr} {K : Frame} {Ks : List Frame}
    {Q1 Q : Val → HPred M}
    (hspec : ⊢ hoare P1 e Q1 E)
    (hpre : P ⊢ P1 ∗ F)
    (hcont : ∀ v, ⊢ hoare (Q1 v ∗ F) (Frame.fills (K :: Ks) (.val v)) Q E) :
    ⊢ hoare P (Frame.fills (K :: Ks) e) Q E :=
  hoare_bind_ctxs (hoare_ramified hspec hpre (fun _ => entails_refl)) hcont

theorem hoare_spec_bind_later {P P1 L F : HPred M} {e : Expr} {K : Frame} {Ks : List Frame}
    {Q1 Q : Val → HPred M}
    (hnv : Expr.toVal e = none)
    (hspec : ⊢ hoare P1 e Q1 E)
    (hpre : P ⊢ P1 ∗ ((▷ L) ∗ F))
    (hcont : ∀ v, ⊢ hoare (Q1 v ∗ (L ∗ F)) (Frame.fills (K :: Ks) (.val v)) Q E) :
    ⊢ hoare P (Frame.fills (K :: Ks) e) Q E :=
  hoare_bind_ctxs
    (hoare_ramified (hspec.trans (hoare_frame_step (R := L) hnv))
      (hpre.trans (entails_of_eq (by sep_ac)))
      (fun _ => entails_of_eq (by sep_ac)))
    hcont

theorem hoare_ifz_nz_later {L P : HPred M} {m : ℤ} {e1 e2 : Expr} {Q : Val → HPred M}
    (hm : m ≠ 0)
    (h : ⊢ hoare (L ∗ P) e2 Q E) :
    ⊢ hoare ((▷ L) ∗ P) [e| ifz ~m then ~e1 else ~e2] Q E := by
  have := ifz_nz_redex hm e1 e2
  exact hoare_pure_later h

theorem hoare_inv_last {P I F : HPred M} {ι : Loc} {e : Expr} [Atomic e]
    {Q : Val → HPred M}
    (hι : ι ∈ E)
    (hpre : P ⊢ ownInv ι I ∗ F)
    (hcont : ⊢ hoare ((▷ I) ∗ (ownInv ι I ∗ F)) e (fun v => I ∗ Q v) (E \ {ι})) :
    ⊢ hoare P e Q E :=
  hoare_pre_of
    (hpre.trans ((sepConj_mono_l ownInv_dup).trans (entails_of_eq sepConj_assoc)))
    ((hcont.trans (hoare_post (fun _ => sepConj_mono_l HPred.later_intro))).trans
      (hoare_inv_open_l hι))

theorem hoare_inv_bind {P I F : HPred M} {ι : Loc} {e : Expr} [Atomic e]
    {K : Frame} {Ks : List Frame} {Q : Val → HPred M}
    (hι : ι ∈ E)
    (hpre : P ⊢ ownInv ι I ∗ F)
    (hcont : ⊢ hoare ((▷ I) ∗ (ownInv ι I ∗ F)) e
      (fun v => I ∗ wp true E (Frame.fills (K :: Ks) (.val v)) Q) (E \ {ι})) :
    ⊢ hoare P (Frame.fills (K :: Ks) e) Q E :=
  hoare_bind_ctxs (hoare_inv_last hι hpre hcont) (fun _ => hoare_of_wp entails_refl)

theorem loebHyp_dup {A : Type} {Pf : A → HPred M} {ef : A → Expr}
    {Φ : A → Val → HPred M} :
    (∀ₛ y, hoare (Pf y) (ef y) (Φ y) E) ⊢
      (∀ₛ y, hoare (Pf y) (ef y) (Φ y) E) ∗ (∀ₛ y, hoare (Pf y) (ef y) (Φ y) E) :=
  have hbox : (∀ₛ y, hoare (Pf y) (ef y) (Φ y) E) ⊢ □ (∀ₛ y, hoare (Pf y) (ef y) (Φ y) E) :=
    HPred.all_intro (fun y => (HPred.all_elim y).trans persistent_hoare.intro)
  hbox.trans (persistently_dup.trans (sepConj_mono persistently_elim persistently_elim))

theorem hoare_loeb_call {A : Type} {Pf : A → HPred M} {ef : A → Expr}
    {Φ : A → Val → HPred M} (x : A) :
    ⊢ hoare ((∀ₛ y, hoare (Pf y) (ef y) (Φ y) E) ∗ Pf x) (ef x)
      (fun v => (∀ₛ y, hoare (Pf y) (ef y) (Φ y) E) ∗ Φ x v) E :=
  hoare_pre_of ((sepConj_mono_l loebHyp_dup).trans (entails_of_eq sepConj_assoc))
    ((hoare_loeb_apply x).trans hoare_frame)

end Rules

open Lean Meta Elab Tactic

initialize specExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ass => ass.foldl (· ++ ·) #[]
  }

initialize registerBuiltinAttribute {
  name := `hoare_spec
  descr := "a specification `hoare_step` may apply"
  add := fun decl _ _ => modifyEnv (specExt.addEntry · decl)
}

inductive Kind where
  | triple
  | upd
  | ent
  deriving BEq

structure View where
  kind : Kind
  pre : Lean.Expr
  prog : Lean.Expr
  rhs : Lean.Expr

def view? (g : MVarId) : MetaM (Option View) := do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``Indirection.Entails && ty.getAppNumArgs ≥ 2 do return none
  let lhs := ty.appFn!.appArg!.consumeMData
  let rhs := ty.appArg!.consumeMData
  if lhs.isAppOf ``empSep && rhs.isAppOf ``Indirection.Wp.hoare && rhs.getAppNumArgs ≥ 4 then
    let a := rhs.getAppArgs
    return some { kind := .triple, pre := a[a.size - 4]!, prog := a[a.size - 3]!, rhs }
  if rhs.isAppOf ``Indirection.fupd && rhs.getAppNumArgs ≥ 3 then
    return some { kind := .upd, pre := lhs, prog := default, rhs }
  return some { kind := .ent, pre := lhs, prog := default, rhs }

partial def conjuncts (e : Lean.Expr) : List Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOf ``sepConj && e.getAppNumArgs ≥ 2 then
    conjuncts e.appFn!.appArg! ++ conjuncts e.appArg!
  else [e]

def isEmp (e : Lean.Expr) : Bool := e.consumeMData.isAppOf ``empSep

def laterBody? (e : Lean.Expr) : Option Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOf ``HPred.later && e.getAppNumArgs ≥ 1 then some e.appArg!.consumeMData else none

def isLater (e : Lean.Expr) : Bool := (laterBody? e).isSome

def stx (e : Lean.Expr) : TacticM Term := Term.exprToSyntax e

def sepStx : List Term → TacticM Term
  | [] => `(empSep)
  | [a] => pure a
  | a :: as => do `($a ∗ $(← sepStx as))

def sepOf (es : List Lean.Expr) : TacticM Term := do sepStx (← es.mapM stx)

def pick (p : Lean.Expr → MetaM Bool) : List Lean.Expr → MetaM (Option (Lean.Expr × List Lean.Expr))
  | [] => pure none
  | c :: cs => do
    if ← p c then return some (c, cs)
    match ← pick p cs with
    | some (d, ds) => return some (d, c :: ds)
    | none => return none

def attempt (x : TacticM Unit) : TacticM (Option Exception) := do
  let s ← saveState
  try
    withoutRecover x
    return none
  catch ex =>
    s.restore
    return some ex

def tagIs (g : MVarId) (s : String) : MetaM Bool := do
  match (← g.getTag).eraseMacroScopes with
  | .str _ t => return t == s
  | _ => return false

def finish (gs : List MVarId) (cont : MVarId) (side : List MVarId) : TacticM Unit := do
  let mut out := [cont]
  for m in side ++ gs do
    if !(← m.isAssigned) && !out.contains m then out := out ++ [m]
  replaceMainGoal out

def closeBy (g : MVarId) (tacs : List (TSyntax `tactic)) : TacticM Bool := do
  for t in tacs do
    let s ← saveState
    try
      let gs ← Tactic.run g (withoutRecover (evalTactic t))
      if gs.isEmpty then return true
      s.restore
    catch _ => s.restore
  return false

def changePre (k : Kind) (newPre : Term) : TacticM Unit := do
  let g ← getMainGoal
  let rule ← match k with
    | .triple => `(hoare_pre_of (P1 := $newPre))
    | _ => `(ent_pre (P1 := $newPre))
  let gs ← Tactic.run g (withoutRecover (evalTactic (← `(tactic| apply $rule))))
  let mut cont : Option MVarId := none
  for m in gs do
    if ← tagIs m "hpre" then
      let ok ← closeBy m [
        ← `(tactic| exact entails_refl),
        ← `(tactic| (apply entails_of_eq; sep_ac)),
        ← `(tactic| (apply entails_of_eq
                     simp only [later_sepConj, HPred.later_or, sepConj_emp_l, sepConj_emp_r,
                       sepConj_assoc])),
        ← `(tactic| (apply entails_of_eq
                     simp only [later_sepConj, HPred.later_or, sepConj_emp_l, sepConj_emp_r,
                       sepConj_assoc]
                     sep_ac)),
        ← `(tactic| xsimpl)]
      unless ok do throwError "internal error: could not rearrange PRE into{indentD newPre}"
    else if ← tagIs m "hcont" then cont := some m
  let some c := cont | throwError "internal error: no continuation goal"
  finish gs c []

def applyRule (rule : Term) : TacticM (List MVarId) := do
  let g ← getMainGoal
  Tactic.run g (withoutRecover (evalTactic (← `(tactic| apply $rule))))

def runOn (g : MVarId) (tac : TSyntax `tactic) : TacticM (List MVarId) :=
  Tactic.run g (withoutRecover (evalTactic tac))

def isEntGoal (g : MVarId) : MetaM Bool := do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  return ty.getForallBody.isAppOf ``Indirection.Entails

def framePreCore (g : MVarId) (what : MessageData) : TacticM (List MVarId) := do
  let gs ← try runOn g (← `(tactic| xsimpl)) catch ex =>
    throwError "{what}\n{ex.toMessageData}"
  for m in gs do
    if ← isEntGoal m then
      throwError "{what}\nremaining obligation:{indentD (MessageData.ofGoal m)}"
  return gs

def framePre (g : MVarId) (what : MessageData) : TacticM (List MVarId) := do
  let s ← saveState
  try framePreCore g what
  catch ex =>
    s.restore
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    let rhs := ty.appArg!.consumeMData
    unless rhs.isAppOf ``sepConj && rhs.getAppNumArgs ≥ 2 do throw ex
    let wanted := conjuncts rhs.appFn!.appArg!
    let some frame := (conjuncts rhs.appArg!).getLast? | throw ex
    unless frame.isMVar && wanted.any (·.getAppFn.isMVar) do throw ex
    let unit ← g.withContext do
      Tactic.elabTermEnsuringType (← `(empSep)) (← inferType frame)
    frame.mvarId!.assign unit
    try framePreCore g what
    catch _ =>
      s.restore
      throwError "{ex.toMessageData}\nthe specification's precondition is a variable; instantiate it explicitly"

def normCode : TacticM Unit := do
  evalTactic (← `(tactic| (
    try beta_reduce
    try simp only [Frame.fills, List.foldr, Frame.fill]
    norm_subst
    try simp (disch := simp) only [casRes_succ, casNew_succ, casRes_fail, casNew_fail])))

partial def normLoop (names : IO.Ref (List Ident)) (fuel : Nat) : TacticM Unit :=
  withMainContext do
  if fuel == 0 then return
  let next := normLoop names (fuel - 1)
  let popName : TacticM (Option Ident) := do
    match ← names.get with
    | [] => return none
    | n :: ns => names.set ns; return some n
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isForall && ty.getForallBody.isAppOf ``Indirection.Entails then
    evalTactic (← `(tactic| intro))
    return ← next
  let some v ← view? g | return
  let cs := conjuncts v.pre
  if cs.length > 1 && cs.any isEmp then
    changePre v.kind (← sepOf (cs.filter (!isEmp ·)))
    return ← next
  let distr? ← cs.findM? fun c => do
    match laterBody? c with
    | some b => return b.isAppOf ``sepConj || b.isAppOf ``HPred.or
    | none => return false
  if distr?.isSome then
    let parts ← cs.mapM fun c => do
      match laterBody? c with
      | some b =>
        if b.isAppOf ``sepConj then
          sepStx (← (conjuncts b).mapM fun d => do `(▷ $(← stx d)))
        else if b.isAppOf ``HPred.or && b.getAppNumArgs ≥ 2 then
          `((▷ $(← stx b.appFn!.appArg!)) ∨ₕ (▷ $(← stx b.appArg!)))
        else stx c
      | none => stx c
    changePre v.kind (← sepStx parts)
    return ← next
  if v.kind != .ent then
    let timeless (c : Lean.Expr) : MetaM Bool := do
      match laterBody? c with
      | some b =>
        try
          return (← synthInstance? (← mkAppM ``Timeless #[b])).isSome
        catch _ => return false
      | none => return false
    if let some (c, rest) ← pick timeless cs then
      changePre v.kind (← `($(← stx c) ∗ $(← sepOf rest)))
      if v.kind == .triple then evalTactic (← `(tactic| apply hoare_timeless))
      else evalTactic (← `(tactic| apply upd_timeless))
      return ← next
    for c in cs do
      let d := c.consumeMData
      let rule? ←
        if d.isAppOf ``Indirection.fupd && d.getAppNumArgs ≥ 3 then
          let a := d.getAppArgs
          if a[a.size - 3]! == a[a.size - 2]! then
            if v.kind == .triple then pure (some (← `(hoare_strip_fupd)))
            else pure (some (← `(upd_strip_fupd)))
          else pure none
        else if d.isAppOf ``Indirection.bupd then
          if v.kind == .triple then pure (some (← `(hoare_strip_bupd)))
          else pure (some (← `(upd_strip_bupd)))
        else pure none
      if let some rule := rule? then
        let r ← attempt do
          changePre v.kind (← `($(← stx c) ∗ $(← sepOf (cs.erase c))))
          evalTactic (← `(tactic| apply $rule))
        if r.isNone then return ← next
  if let some (c, rest) ← pick (fun c => pure (c.isAppOf ``HPred.ex)) cs then
    changePre v.kind (← `($(← stx c) ∗ $(← sepOf rest)))
    if v.kind == .triple then evalTactic (← `(tactic| apply hoare_ex_frame))
    else evalTactic (← `(tactic| apply ex_sep_elim))
    match ← popName with
    | some n => evalTactic (← `(tactic| intro $n:ident))
    | none => evalTactic (← `(tactic| intro))
    return ← next
  if let some (c, rest) ← pick (fun c => pure (c.isAppOf ``prop)) cs then
    changePre v.kind (← `($(← stx c) ∗ $(← sepOf rest)))
    if v.kind == .triple then evalTactic (← `(tactic| apply hoare_pure_sep_l))
    else evalTactic (← `(tactic| apply sepConj_pure_elim_l))
    let g ← getMainGoal
    let closed := !(← instantiateMVars (← g.getType)).hasExprMVar
    let (h, g) ← match ← popName with
      | some n => g.intro n.getId
      | none => g.intro1
    replaceMainGoal [g]
    if closed then
      let g2 ← g.withContext do
        let ty ← instantiateMVars (← h.getType)
        match ty.eq? with
        | some (_, a, b) =>
          try
            if a.isFVar then pure (← substCore g h (symm := false)).2
            else if b.isFVar then pure (← substCore g h (symm := true)).2
            else pure g
          catch _ => pure g
        | none => pure g
      replaceMainGoal [g2]
    return ← next

def normalise (names : List Ident := []) : TacticM Unit := do
  let rest ← IO.mkRef names
  unless (← getUnsolvedGoals).isEmpty do
    normCode
    normLoop rest 200
    unless (← getUnsolvedGoals).isEmpty do normCode
  for n in ← rest.get do
    logWarningAt n m!"unused name `{n.getId}`: nothing was introduced for it"

partial def focus (e : Lean.Expr) : MetaM (List (Name × Nat) × String × Lean.Expr) := do
  let e ← whnfR e
  let some c := e.getAppFn.constName? | return ([], "opaque", e)
  unless c.getPrefix == ``Indirection.Lang.Expr do return ([], "opaque", e)
  let a := e.getAppArgs
  let head := c.getString!
  let isVal (x : Lean.Expr) : MetaM Bool := do
    return (← whnfR x).isAppOf ``Indirection.Lang.Expr.val
  let under (frame : String) (n : Nat) (hole : Lean.Expr) := do
    let (fs, r, x) ← focus hole
    return ((``Indirection.Frame ++ Name.mkSimple frame, n) :: fs, r, x)
  let binary (l r : String) := do
    if !(← isVal a[0]!) then under l 1 a[0]!
    else if !(← isVal a[1]!) then under r 1 a[1]!
    else return ([], head, e)
  let unary (k : String) := do
    if !(← isVal a[0]!) then under k 0 a[0]! else return ([], head, e)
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
  | "letin" => if !(← isVal a[1]!) then under "letK" 2 a[1]! else return ([], head, e)
  | "ifz" => if !(← isVal a[0]!) then under "ifzK" 2 a[0]! else return ([], head, e)
  | "case" => if !(← isVal a[0]!) then under "caseK" 4 a[0]! else return ([], head, e)
  | "cas" =>
    if !(← isVal a[0]!) then under "casL" 2 a[0]!
    else if !(← isVal a[1]!) then under "casM" 2 a[1]!
    else if !(← isVal a[2]!) then under "casR" 2 a[2]!
    else return ([], head, e)
  | _ => return ([], head, e)

def frameStx (p : Name × Nat) : TacticM Term := do
  let holes : Array Term := Array.replicate p.2 (← `(_))
  if holes.isEmpty then `($(mkCIdent p.1)) else `($(mkCIdent p.1) $holes*)

def builtin? : String → Option Name
  | "load" => some ``Indirection.hoare_load
  | "store" => some ``Indirection.hoare_store
  | "faa" => some ``Indirection.hoare_faa
  | "ref" => some ``Indirection.hoare_ref
  | "cas" => some ``Indirection.hoare_cas
  | _ => none

def closeTrivial (gs : List MVarId) : TacticM (List MVarId) := do
  let mut out := []
  for g in gs do
    if ← g.isAssigned then continue
    let ty ← instantiateMVars (← g.getType)
    if ty.isConstOf ``Unit then
      g.assign (mkConst ``Unit.unit)
    else if ← isProp ty then
      out := out ++ (← runOn g (← `(tactic| first
        | exact Mask.mem_top _
        | assumption
        | skip)))
    else out := out ++ [g]
  return out

def stepSpecAt (spec : Term) (frames : List (Name × Nat)) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let some v ← view? g | throwError "the goal is not a triple"
  let cs := conjuncts v.pre
  let (laters, rest) := cs.partition isLater
  let run (later : Bool) : TacticM Unit := withMainContext do
    let rule ← match frames, later with
      | [], false => `(hoare_spec_last)
      | [], true =>
        `(hoare_spec_last_later (L := $(← sepOf (laters.filterMap laterBody?))))
      | f :: fs, false =>
        `(hoare_spec_bind (K := $(← frameStx f)) (Ks := [$(← fs.toArray.mapM frameStx),*]))
      | f :: fs, true =>
        `(hoare_spec_bind_later (L := $(← sepOf (laters.filterMap laterBody?)))
            (K := $(← frameStx f)) (Ks := [$(← fs.toArray.mapM frameStx),*]))
    if later then
      changePre .triple
        (← `((▷ $(← sepOf (laters.filterMap laterBody?))) ∗ $(← sepOf rest)))
    let gs ← applyRule rule
    let mut side : List MVarId := []
    let mut main : Option MVarId := none
    for m in gs do
      if ← tagIs m "hspec" then
        let r ← Tactic.run m
          (withoutRecover (withTransparency .all (evalTactic (← `(tactic| apply $spec)))))
        side := side ++ (← closeTrivial r)
    for m in gs do
      if ← tagIs m "hnv" then
        discard <| runOn m (← `(tactic| rfl))
    for m in gs do
      if ← tagIs m "hpre" then
        side := side ++ (← framePre m
          m!"the precondition of the specification was not found in PRE")
    for m in gs do
      if ← tagIs m "hcont" then main := some m
    let some cont := main | throwError "internal error: no continuation goal"
    finish gs cont side
  if laters.isEmpty then run false
  else if (← attempt (run true)).isSome then run false

def loebSpec? (c : Lean.Expr) : TacticM (Option Term) := do
  let c := c.consumeMData
  unless c.isAppOf ``HPred.all && c.getAppNumArgs ≥ 1 do return none
  lambdaTelescope c.appArg! fun xs body => do
    let body := body.consumeMData
    unless xs.size == 1 && body.isAppOf ``Indirection.Wp.hoare && body.getAppNumArgs ≥ 4 do
      return none
    let a := body.getAppArgs
    let pf ← mkLambdaFVars xs a[a.size - 4]!
    let ef ← mkLambdaFVars xs a[a.size - 3]!
    let phi ← mkLambdaFVars xs a[a.size - 2]!
    return some (← `(hoare_loeb_call (Pf := $(← stx pf)) (ef := $(← stx ef))
      (Φ := $(← stx phi)) _))

def tryPure : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let some v ← view? g | return false
  let cs := conjuncts v.pre
  let (laters, rest) := cs.partition isLater
  let nonzero (rule : Term) : TacticM Unit := do
    let gs ← applyRule rule
    let mut cont : Option MVarId := none
    for m in gs do
      if ← tagIs m "hm" then
        unless ← closeBy m [← `(tactic| assumption), ← `(tactic| decide), ← `(tactic| omega),
            ← `(tactic| simp)] do
          throwError "cannot show the scrutinee is nonzero"
      else if ← tagIs m "h" then cont := some m
    let some c := cont | throwError "internal error: no continuation goal"
    finish gs c []
  if laters.isEmpty then
    if (← attempt (do evalTactic (← `(tactic| hoare_pure)))).isNone then return true
    if (← attempt (do nonzero (← `(hoare_ifz_nz)))).isNone then return true
    return false
  else
    let merge : TacticM Unit := do
      changePre .triple
        (← `((▷ $(← sepOf (laters.filterMap laterBody?))) ∗ $(← sepOf rest)))
    if (← attempt (do merge; evalTactic (← `(tactic| apply hoare_pure_later)))).isNone then
      return true
    if (← attempt (do merge; nonzero (← `(hoare_ifz_nz_later)))).isNone then return true
    return false

partial def unfoldCall (anonOnly : Bool) (unfolded : List Name := []) : TacticM Bool :=
  withMainContext do
  let g ← getMainGoal
  let some v ← view? g | return false
  let (_, head, redex) ← focus (← whnfR v.prog)
  unless head == "app" && redex.getAppNumArgs == 2 do return false
  let fn ← whnfR redex.appFn!.appArg!
  let arg ← whnfR redex.appArg!
  unless fn.isAppOf ``Indirection.Lang.Expr.val && arg.isAppOf ``Indirection.Lang.Expr.val do
    return false
  let fv ← whnfR fn.appArg!
  if !fv.isAppOf ``Indirection.Lang.Val.recv then
    let some c := fv.getAppFn.constName? | return false
    if (← attempt (do evalTactic (← `(tactic| unfold $(mkCIdent c):ident)))).isSome then
      return false
    return ← unfoldCall anonOnly (c :: unfolded)
  let a := fv.getAppArgs
  unless a.size == 3 do return false
  if anonOnly && !(← whnfR a[0]!).isAppOf ``Indirection.Binder.anon then return false
  let nm := mkIdent `hoare_step_beta
  evalTactic (← `(tactic|
    have $nm := beta_redex $(← stx a[0]!) $(← stx a[1]!) $(← stx a[2]!) $(← stx arg.appArg!)))
  let ok ← tryPure
  evalTactic (← `(tactic| try clear $nm))
  if ok then
    normCode
    for c in unfolded do
      evalTactic (← `(tactic| try rw [← $(mkCIdent c):ident]))
  return ok

def hasLaterHyp (pre : Lean.Expr) : Bool :=
  (conjuncts pre).any fun c =>
    match laterBody? c with
    | some b => b.isAppOf ``HPred.all
    | none => false

def stepTriple (spec? : Option Term) (unfoldRec : Bool) (log : MessageData → TacticM Unit) :
    TacticM Unit :=
  withMainContext do
  let g ← getMainGoal
  let some v ← view? g | throwError "hoare_step: the goal is not a triple"
  let e ← whnfR v.prog
  if e.isAppOf ``Indirection.Lang.Expr.val then
    evalTactic (← `(tactic| apply hoare_val_upd))
    log m!"hoare_step: the program is a value; the postcondition remains"
    return
  let (frames, head, redex) ← focus e
  let depths := List.range (frames.length + 1)
  let frameErr ← IO.mkRef (none : Option MessageData)
  let trySpec (s : Term) (what : MessageData) : TacticM Bool := do
    for k in depths do
      match ← attempt (stepSpecAt s (frames.take k)) with
      | none =>
        log m!"hoare_step: applied {what}"
        return true
      | some ex =>
        let msg := ex.toMessageData
        if (← msg.toString).startsWith "the precondition" then
          frameErr.set (some m!"{what}: {msg}")
    return false
  if let some s := spec? then
    if ← trySpec s m!"`{s}`" then return
    match ← frameErr.get with
    | some msg => throwError "hoare_step: {msg}"
    | none =>
      throwError "hoare_step: `{s}` does not apply to any expression in evaluation position; the next redex is{indentExpr redex}"
  if ← tryPure then
    log m!"hoare_step: pure step"
    return
  for c in conjuncts v.pre do
    if let some s ← loebSpec? c then
      if ← trySpec s m!"the induction hypothesis" then return
  for n in specExt.getState (← getEnv) do
    if ← trySpec (mkCIdent n) m!"`{.ofConstName n}`" then return
  if let some b := builtin? head then
    match ← attempt (stepSpecAt (mkCIdent b) frames) with
    | none =>
      log m!"hoare_step: applied `{.ofConstName b}`"
      return
    | some ex =>
      throwError "hoare_step: `{.ofConstName b}` applies to{indentExpr redex}\nbut {ex.toMessageData}\nif the missing resource is inside an invariant, open it with `hoare_inv`"
  if let some msg ← frameErr.get then
    throwError "hoare_step: {msg}"
  if head == "app" then
    let s ← saveState
    if ← unfoldCall (anonOnly := !(unfoldRec || hasLaterHyp v.pre)) then
      log m!"hoare_step: unfolded the function"
      return
    s.restore
  match head with
  | "app" =>
    throwError "hoare_step: no specification for the call{indentExpr redex}\ngive one with `hoare_step h`, tag one with `@[hoare_spec]`, use `hoare_loeb` for a recursive function, or unfold the function"
  | "fork" =>
    throwError "hoare_step: `fork` is not automated; split PRE with `apply hoare_fork_bind`"
  | "ifz" =>
    throwError "hoare_step: cannot decide whether the scrutinee is zero in{indentExpr redex}"
  | "case" =>
    throwError "hoare_step: the scrutinee is not an `inl` or `inr` in{indentExpr redex}"
  | "opaque" =>
    throwError "hoare_step: the program is not in constructor form; unfold it or give a specification:{indentExpr redex}"
  | _ => throwError "hoare_step: stuck on{indentExpr redex}"

def stepUpd (log : MessageData → TacticM Unit) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let some v ← view? g | throwError "hoare_step: the goal is not an entailment"
  let body := conjuncts v.rhs.appArg!
  if body.length ≥ 2 && body.getLast!.isAppOf ``Indirection.wp then
    let gs ← applyRule (← `(upd_cont))
    let mut side : List MVarId := []
    let mut main : Option MVarId := none
    for m in gs do
      if ← tagIs m "hpre" then
        side := side ++ (← framePre m
          m!"hoare_step: cannot close the invariant: its body was not found in PRE")
    for m in gs do
      if ← tagIs m "hcont" then main := some m
    let some cont := main | throwError "internal error: no continuation goal"
    finish gs cont side
    log m!"hoare_step: closed the invariant and resumed the program"
  else
    evalTactic (← `(tactic| apply upd_intro))
    log m!"hoare_step: dropped the update"

def step (spec? : Option Term) (names : List Ident) (verbose : Bool)
    (unfoldRec : Bool := true) : TacticM Unit := do
  let log (m : MessageData) : TacticM Unit := if verbose then logInfo m else pure ()
  normalise
  let g ← getMainGoal
  let some v ← view? g | throwError "hoare_step: the goal is not a triple or an entailment"
  match v.kind with
  | .triple => stepTriple spec? unfoldRec log
  | .upd => stepUpd log
  | .ent =>
    throwError "hoare_step: the program has finished; close the entailment with `xsimpl`"
  normalise names

syntax (name := protoStep) (priority := high)
  "hoare_step" (ppSpace colGt term:max)? (" with" (ppSpace colGt ident)+)? : tactic
syntax (name := protoStepQ)
  "hoare_step?" (ppSpace colGt term:max)? (" with" (ppSpace colGt ident)+)? : tactic
syntax (name := protoSteps) (priority := high) "hoare_steps" : tactic
syntax (name := protoNorm) "hoare_norm" (" with" (ppSpace colGt ident)+)? : tactic
syntax (name := protoUpd) "hoare_upd " term:max (" with" (ppSpace colGt ident)+)? : tactic
syntax (name := protoInv) "hoare_inv " term:max (" with" (ppSpace colGt ident)+)? : tactic
syntax (name := protoCases) "hoare_cases" : tactic
syntax (name := protoLoeb) "hoare_loeb" (" generalizing " ident)? : tactic

elab_rules : tactic
  | `(tactic| hoare_step $[$s]? $[with $ns*]?) =>
    step s ((ns.getD #[]).toList) false

elab_rules : tactic
  | `(tactic| hoare_step? $[$s]? $[with $ns*]?) =>
    step s ((ns.getD #[]).toList) true

elab_rules : tactic
  | `(tactic| hoare_steps) => do
    let isTriple : TacticM Bool := do
      match ← getUnsolvedGoals with
      | [] => return false
      | g :: _ => return (← view? g).any (·.kind == .triple)
    unless ← isTriple do throwError "hoare_steps: the goal is not a triple"
    step none [] false (unfoldRec := false)
    let mut fuel := 500
    while fuel > 0 && (← isTriple) do
      fuel := fuel - 1
      if (← attempt (step none [] false (unfoldRec := false))).isSome then break

elab_rules : tactic
  | `(tactic| hoare_norm $[with $ns*]?) => normalise ((ns.getD #[]).toList)

elab_rules : tactic
  | `(tactic| hoare_upd $h $[with $ns*]?) => do
    normalise
    let g ← getMainGoal
    let some v ← view? g | throwError "hoare_upd: the goal is not a triple or an entailment"
    let rules ← match v.kind with
      | .triple => pure [← `(hoare_upd_fupd (hu := $h)), ← `(hoare_upd_bupd (hu := $h)),
          ← `(hoare_upd_ent (hu := $h))]
      | .upd => pure [← `(upd_fupd (hu := $h)), ← `(upd_bupd (hu := $h)),
          ← `(upd_ent (hu := $h))]
      | .ent => pure [← `(upd_ent (hu := $h))]
    let mut err : Option MessageData := none
    for rule in rules do
      let r ← attempt do
        let gs ← applyRule rule
        let mut side : List MVarId := []
        let mut main : Option MVarId := none
        for m in gs do
          if ← tagIs m "hpre" then
            side := side ++ (← framePre m
              m!"hoare_upd: the left-hand side of `{h}` was not found in PRE")
        for m in gs do
          if ← tagIs m "hcont" then main := some m
          else if !(← tagIs m "hpre") && !(← m.isAssigned) then side := side ++ [m]
        let some cont := main | throwError "internal error: no continuation goal"
        finish gs cont side
      match r with
      | none =>
        normalise ((ns.getD #[]).toList)
        return
      | some ex =>
        let msg := ex.toMessageData
        if err.isNone || (← msg.toString).startsWith "hoare_upd" then err := some msg
    throwError "{err.getD m!"hoare_upd: `{h}` is not an entailment"}"

elab_rules : tactic
  | `(tactic| hoare_inv $ι $[with $ns*]?) => do
    normalise
    withMainContext do
    let g ← getMainGoal
    let some v ← view? g | throwError "hoare_inv: the goal is not a triple"
    unless v.kind == .triple do throwError "hoare_inv: the goal is not a triple"
    let (frames, _, redex) ← focus (← whnfR v.prog)
    let rule ← match frames with
      | [] => `(hoare_inv_last (ι := $ι))
      | f :: fs =>
        `(hoare_inv_bind (ι := $ι) (K := $(← frameStx f))
            (Ks := [$(← fs.toArray.mapM frameStx),*]))
    let gs ← try applyRule rule catch ex =>
      throwError "hoare_inv: cannot open an invariant around{indentExpr redex}\nthe next redex must be atomic\n{ex.toMessageData}"
    let mut side : List MVarId := []
    let mut main : Option MVarId := none
    for m in gs do
      if ← tagIs m "hι" then
        side := side ++ (← runOn m (← `(tactic| first
          | exact Mask.mem_top _
          | assumption
          | skip)))
    for m in gs do
      if ← tagIs m "hpre" then
        side := side ++ (← framePre m m!"hoare_inv: no invariant `inv {ι} _` in PRE")
    for m in gs do
      if ← tagIs m "hcont" then main := some m
    let some cont := main | throwError "internal error: no continuation goal"
    finish gs cont side
    normalise ((ns.getD #[]).toList)

elab_rules : tactic
  | `(tactic| hoare_cases) => do
    normalise
    withMainContext do
    let g ← getMainGoal
    let some v ← view? g | throwError "hoare_cases: the goal is not a triple or an entailment"
    let some (c, rest) ← pick (fun c => pure (c.isAppOf ``HPred.or)) (conjuncts v.pre)
      | throwError "hoare_cases: no disjunction in PRE"
    changePre v.kind (← `($(← stx c) ∗ $(← sepOf rest)))
    let rule ← if v.kind == .triple then `(hoare_or_frame) else `(ent_or)
    let gs ← applyRule rule
    let mut out : List MVarId := []
    for m in gs do
      out := out ++ (← Tactic.run m (normalise))
    replaceMainGoal out

elab_rules : tactic
  | `(tactic| hoare_loeb $[generalizing $n?]?) => withMainContext do
    let g ← getMainGoal
    let some v ← view? g | throwError "hoare_loeb: the goal is not a triple"
    unless v.kind == .triple do throwError "hoare_loeb: the goal is not a triple"
    let ra := v.rhs.getAppArgs
    let P := ra[ra.size - 4]!
    let e := ra[ra.size - 3]!
    let Q := ra[ra.size - 2]!
    let (pf, ef, qf, x) ← match n? with
      | none =>
        let u := mkConst ``Unit
        pure (mkLambda `_ .default u P, mkLambda `_ .default u e, mkLambda `_ .default u Q,
          ← `(()))
      | some n =>
        let fv ← getFVarId n
        let xs := #[mkFVar fv]
        pure (← mkLambdaFVars xs P, ← mkLambdaFVars xs e, ← mkLambdaFVars xs Q, (n : Term))
    evalTactic (← `(tactic|
      refine Wp.hoare_loeb (Pf := $(← stx pf)) (ef := $(← stx ef)) (Φ := $(← stx qf)) ?_ $x))
    match n? with
    | some n => evalTactic (← `(tactic| intro $n:ident))
    | none => evalTactic (← `(tactic| intro _))
    normalise

end HoareProto

end Indirection

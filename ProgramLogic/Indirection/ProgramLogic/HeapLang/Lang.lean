import Autosubst2.Deriving
import Indirection.ProgramLogic.Logic.GHeapWorld
import Indirection.ProgramLogic.RA.Map
import Indirection.ProgramLogic.RA.Ex
import Indirection.ProgramLogic.Language

open scoped Classical

namespace Indirection

/-! # HeapLang -/

namespace Lang

open Autosubst2

mutual

inductive Expr : Nat → Type
  | val {k} : Val k → Expr k
  | var {k} : Idx k → Expr k
  | app {k} : Expr k → Expr k → Expr k
  /-- `letin e1 e2` is `let x = e1 in e2`, binding `x` (de Bruijn 0) in `e2` -/
  | letin {k} : Expr k → Expr (k + 1) → Expr k
  | ifz {k} : Expr k → Expr k → Expr k → Expr k
  | add {k} : Expr k → Expr k → Expr k
  | mul {k} : Expr k → Expr k → Expr k
  | le {k} : Expr k → Expr k → Expr k
  | eq {k} : Expr k → Expr k → Expr k
  | ref {k} : Expr k → Expr k
  | load {k} : Expr k → Expr k
  | store {k} : Expr k → Expr k → Expr k
  /-- Atomic fetch-and-add. `faa l k` adds `k` to the integer at `l`, returning the old value. -/
  | faa {k} : Expr k → Expr k → Expr k
  /-- Atomic compare-and-set. `cas l v1 v2` writes `v2` to `l` if `l` currently holds `v1`, returning `0` on success and `1` on failure -/
  | cas {k} : Expr k → Expr k → Expr k → Expr k
  | fork {k} : Expr k → Expr k
  | pair {k} : Expr k → Expr k → Expr k
  | fst {k} : Expr k → Expr k
  | snd {k} : Expr k → Expr k
  | inj1 {k} : Expr k → Expr k
  | inj2 {k} : Expr k → Expr k
  | case {k} : Expr k → Expr (k + 1) → Expr (k + 1) → Expr k

inductive Val : Nat → Type
  | int {k} : ℤ → Val k
  | unit {k} : Val k
  | loc {k} : Loc → Val k
  /-- Non-recursive closure, one binder -/
  | clos {k} : Expr (k + 1) → Val k
  /-- Recursive closure, two binders. Argument is
  de Bruijn `0` and the recursive function itself is `1` -/
  | recc {k} : Expr (k + 2) → Val k
  | pairv {k} : Val k → Val k → Val k
  /-- Sum type constructors -/
  | inj1 {k} : Val k → Val k
  | inj2 {k} : Val k → Val k
end

derive_autosubst% (unscoped) Expr Val

end Lang

deriving instance DecidableEq for Lang.Expr.U
deriving instance DecidableEq for Lang.Val.U

/-- Runtime values (unscoped, autosubst-generated). -/
abbrev Val := Lang.Val.U
/-- Expressions (unscoped de Bruijn, autosubst-generated). -/
abbrev Expr := Lang.Expr.U

/-- Substitute `u` for de Bruijn index 0 in `e`, decrementing higher indices. -/
abbrev Expr.subst0 : Expr → Expr → Expr := Lang.Expr.U.subst0

/-- Closed runtime values -/
structure CVal where
  v : Val
  subst_eq : ∀ σ, Lang.Val.U.subst σ v = v
  ren_eq : ∀ ξ, Lang.Val.U.ren ξ v = v

instance : CoeHead CVal Val := ⟨CVal.v⟩

def recUnfold (body : Expr) (v : Val) : Expr :=
  Lang.Expr.U.subst
    (Lang.Expr.U.cons (.val v) (Lang.Expr.U.cons (.val (.recc body)) Lang.Expr.U.ids)) body

/-- Physical heap -/
abbrev PHeap := RAMap Loc (Ex Val)

instance : Inhabited PHeap := ⟨∅⟩

/-- Head reduction -/
inductive Head : Expr → PHeap → Expr → PHeap → List Expr → Prop
  | beta (body : Expr) (v : Val) (σ : PHeap) :
      Head (.app (.val (.clos body)) (.val v)) σ (Expr.subst0 body (.val v)) σ []
  /-- Unfolding a recursive closure: one physical step substituting *both* the argument and closure -/
  | recβ (body : Expr) (v : Val) (σ : PHeap) :
      Head (.app (.val (.recc body)) (.val v)) σ (recUnfold body v) σ []
  | letv (v : Val) (e : Expr) (σ : PHeap) :
      Head (.letin (.val v) e) σ (Expr.subst0 e (.val v)) σ []
  | ifz_zero (e1 e2 : Expr) (σ : PHeap) :
      Head (.ifz (.val (.int 0)) e1 e2) σ e1 σ []
  | ifz_nz (n : ℤ) (e1 e2 : Expr) (σ : PHeap) (h : n ≠ 0) :
      Head (.ifz (.val (.int n)) e1 e2) σ e2 σ []
  | add (m n : ℤ) (σ : PHeap) :
      Head (.add (.val (.int m)) (.val (.int n))) σ (.val (.int (m + n))) σ []
  | mul (m n : ℤ) (σ : PHeap) :
      Head (.mul (.val (.int m)) (.val (.int n))) σ (.val (.int (m * n))) σ []
  | le (m n : ℤ) (σ : PHeap) :
      Head (.le (.val (.int m)) (.val (.int n))) σ
        (.val (.int (if m ≤ n then 0 else 1))) σ []
  | eq (m n : ℤ) (σ : PHeap) :
      Head (.eq (.val (.int m)) (.val (.int n))) σ
        (.val (.int (if m = n then 0 else 1))) σ []
  | ref (v : Val) (σ : PHeap) (l : Loc) (hl : σ.lookup l = none) :
      Head (.ref (.val v)) σ (.val (.loc l)) (σ.insert l (Ex.ex v)) []
  | load (l : Loc) (v : Val) (σ : PHeap) (hσ : σ.lookup l = some (Ex.ex v)) :
      Head (.load (.val (.loc l))) σ (.val v) σ []
  | store (l : Loc) (v : Val) (σ : PHeap) :
      Head (.store (.val (.loc l)) (.val v)) σ (.val .unit)
        (σ.insert l (Ex.ex v)) []
  | faa (l : Loc) (n k : ℤ) (σ : PHeap) (hσ : σ.lookup l = some (Ex.ex (.int n))) :
      Head (.faa (.val (.loc l)) (.val (.int k))) σ (.val (.int n))
        (σ.insert l (Ex.ex (.int (n + k)))) []
  /-- Successful CAS. The cell holds the expected value `v1`, so it is
  updated to `v2`, and result is `0` -/
  | cas_succ (l : Loc) (v1 v2 : Val) (σ : PHeap)
      (hσ : σ.lookup l = some (Ex.ex v1)) :
      Head (.cas (.val (.loc l)) (.val v1) (.val v2)) σ (.val (.int 0))
        (σ.insert l (Ex.ex v2)) []
  /-- Failed CAS: the cell holds some `v ≠ v1`, heap is unchanged,
  result is `1` -/
  | cas_fail (l : Loc) (v v1 v2 : Val) (σ : PHeap)
      (hσ : σ.lookup l = some (Ex.ex v)) (hne : v ≠ v1) :
      Head (.cas (.val (.loc l)) (.val v1) (.val v2)) σ (.val (.int 1)) σ []
  | fork (e : Expr) (σ : PHeap) :
      Head (.fork e) σ (.val .unit) σ [e]
  | pairv (v1 v2 : Val) (σ : PHeap) :
      Head (.pair (.val v1) (.val v2)) σ (.val (.pairv v1 v2)) σ []
  | fst (v1 v2 : Val) (σ : PHeap) :
      Head (.fst (.val (.pairv v1 v2))) σ (.val v1) σ []
  | snd (v1 v2 : Val) (σ : PHeap) :
      Head (.snd (.val (.pairv v1 v2))) σ (.val v2) σ []
  | inj1 (v : Val) (σ : PHeap) :
      Head (.inj1 (.val v)) σ (.val (.inj1 v)) σ []
  | inj2 (v : Val) (σ : PHeap) :
      Head (.inj2 (.val v)) σ (.val (.inj2 v)) σ []
  /-- Case on left injection: run first branch with payload substituted for de Bruijn `0`. -/
  | case1 (v : Val) (e1 e2 : Expr) (σ : PHeap) :
      Head (.case (.val (.inj1 v)) e1 e2) σ (Expr.subst0 e1 (.val v)) σ []
  /-- Case on right -/
  | case2 (v : Val) (e1 e2 : Expr) (σ : PHeap) :
      Head (.case (.val (.inj2 v)) e1 e2) σ (Expr.subst0 e2 (.val v)) σ []

/-! Evaluation frames -/
inductive Frame where
  | appL : Expr → Frame
  | appR : Val → Frame
  | letK : Expr → Frame
  | ifzK : Expr → Expr → Frame
  | addL : Expr → Frame
  | addR : Val → Frame
  | mulL : Expr → Frame
  | mulR : Val → Frame
  | leL : Expr → Frame
  | leR : Val → Frame
  | eqL : Expr → Frame
  | eqR : Val → Frame
  | refK : Frame
  | loadK : Frame
  | storeL : Expr → Frame
  | storeR : Val → Frame
  | faaL : Expr → Frame
  | faaR : Val → Frame
  | casL : Expr → Expr → Frame
  | casM : Val → Expr → Frame
  | casR : Val → Val → Frame
  | pairL : Expr → Frame
  | pairR : Val → Frame
  | fstK : Frame
  | sndK : Frame
  | inj1K : Frame
  | inj2K : Frame
  /-- Scrutinee of `case` -/
  | caseK : Expr → Expr → Frame

/-- Plug an expression into a frame. -/
def Frame.fill : Frame → Expr → Expr
  | .appL e2, e => .app e e2
  | .appR v1, e => .app (.val v1) e
  | .letK e2, e => .letin e e2
  | .ifzK e1 e2, e => .ifz e e1 e2
  | .addL e2, e => .add e e2
  | .addR v1, e => .add (.val v1) e
  | .mulL e2, e => .mul e e2
  | .mulR v1, e => .mul (.val v1) e
  | .leL e2, e => .le e e2
  | .leR v1, e => .le (.val v1) e
  | .eqL e2, e => .eq e e2
  | .eqR v1, e => .eq (.val v1) e
  | .refK, e => .ref e
  | .loadK, e => .load e
  | .storeL e2, e => .store e e2
  | .storeR v1, e => .store (.val v1) e
  | .faaL e2, e => .faa e e2
  | .faaR v1, e => .faa (.val v1) e
  | .casL e2 e3, e => .cas e e2 e3
  | .casM v1 e3, e => .cas (.val v1) e e3
  | .casR v1 v2, e => .cas (.val v1) (.val v2) e
  | .pairL e2, e => .pair e e2
  | .pairR v1, e => .pair (.val v1) e
  | .fstK, e => .fst e
  | .sndK, e => .snd e
  | .inj1K, e => .inj1 e
  | .inj2K, e => .inj2 e
  | .caseK e1 e2, e => .case e e1 e2

/-- Small-step reduction -/
inductive Step : Expr → PHeap → Expr → PHeap → List Expr → Prop
  | head {e σ e' σ' fs} : Head e σ e' σ' fs → Step e σ e' σ' fs
  | frame (K : Frame) {e σ e' σ' fs} :
      Step e σ e' σ' fs → Step (K.fill e) σ (K.fill e') σ' fs

/-! ### Values do not step, redex inversion -/

/-- A value does not take a step. -/
theorem Head.not_val {v : Val} {σ e' σ' fs} : ¬ Head (.val v) σ e' σ' fs := by
  intro h; cases h

/-- Fill never produces a value -/
theorem Frame.fill_ne_val (K : Frame) (e : Expr) (v : Val) : K.fill e ≠ .val v := by
  cases K <;> simp [Frame.fill]

theorem Step.not_val {v : Val} {σ e' σ' fs} (h : Step (.val v) σ e' σ' fs) : False := by
  generalize he : (Lang.Expr.U.val v) = e0 at h
  cases h with
  | head hh => subst he; exact Head.not_val hh
  | frame K hs => exact Frame.fill_ne_val K _ v he.symm

macro "frame_holes_are_vals" : tactic => `(tactic|
  (intro K e0 heq
   cases K <;> cases heq <;> exact ⟨_, rfl⟩))

/-- If all subterms in evaluation position are already values, then the only way e can reduce is by head step -/
theorem Step.val_head {e σ e' σ' fs} (h : Step e σ e' σ' fs)
    (hv : ∀ (K : Frame) e0, e = K.fill e0 → ∃ w, e0 = .val w := by frame_holes_are_vals) :
    Head e σ e' σ' fs := by
  cases h with
  | head hh => exact hh
  | frame K hs =>
    obtain ⟨w, rfl⟩ := hv K _ rfl
    exact (Step.not_val hs).elim

theorem step_fork {e : Expr} {σ e' σ' fs} (h : Step (.fork e) σ e' σ' fs) :
    Head (.fork e) σ e' σ' fs :=
  Step.val_head h

/-! ### Compare-and-set outcomes -/

def casNew (v1 v2 v : Val) : Val := if v = v1 then v2 else v

def casRes (v1 v : Val) : ℤ := if v = v1 then 0 else 1

@[simp] theorem casNew_succ {v1 v2 : Val} : casNew v1 v2 v1 = v2 := by
  simp [casNew]

@[simp] theorem casRes_succ {v1 : Val} : casRes v1 v1 = 0 := by
  simp [casRes]

theorem casNew_fail {v v1 v2 : Val} (h : v ≠ v1) : casNew v1 v2 v = v := by
  simp [casNew, h]

theorem casRes_fail {v v1 : Val} (h : v ≠ v1) : casRes v1 v = 1 := by
  simp [casRes, h]

/-! ## Step and pool inversion lemmas -/

/-- Unique frame decomposition -/
theorem Frame.fill_inj_nonval {F K : Frame} {e e0 : Expr}
    (he : ∀ v, e ≠ .val v) (he0 : ∀ v, e0 ≠ .val v)
    (hE : F.fill e = K.fill e0) : F = K ∧ e = e0 := by
  cases F <;> cases K <;>
    simp only [Frame.fill, Lang.Expr.U.app.injEq, Lang.Expr.U.add.injEq,
      Lang.Expr.U.mul.injEq, Lang.Expr.U.le.injEq, Lang.Expr.U.eq.injEq,
      Lang.Expr.U.letin.injEq, Lang.Expr.U.ifz.injEq, Lang.Expr.U.ref.injEq,
      Lang.Expr.U.load.injEq, Lang.Expr.U.store.injEq, Lang.Expr.U.faa.injEq,
      Lang.Expr.U.val.injEq, Lang.Expr.U.cas.injEq, Lang.Expr.U.pair.injEq,
      Lang.Expr.U.fst.injEq, Lang.Expr.U.snd.injEq, Lang.Expr.U.inj1.injEq,
      Lang.Expr.U.inj2.injEq, Lang.Expr.U.case.injEq, reduceCtorEq] at hE <;>
    first
      | exact absurd hE.1 (he _)
      | exact absurd hE.1.symm (he0 _)
      | exact absurd hE.2.1 (he _)
      | exact absurd hE.2.1.symm (he0 _)
      | ((try casesm* _ ∧ _); subst_vars; exact ⟨rfl, rfl⟩)

/-- Frame inversion for a redex -/
theorem step_frame_inv {F : Frame} {e : Expr} (hnv : ∀ v, e ≠ .val v)
    {σ e2 σ' fs} (h : Step (F.fill e) σ e2 σ' fs) :
    ∃ e0, e2 = F.fill e0 ∧ Step e σ e0 σ' fs := by
  generalize hE : F.fill e = E at h
  cases h with
  | head hh =>
    subst hE
    exfalso
    cases F <;> simp only [Frame.fill] at hh <;> cases hh <;> exact hnv _ rfl
  | frame K hs =>
    obtain ⟨rfl, rfl⟩ :=
      Frame.fill_inj_nonval hnv (fun v hv => Step.not_val (hv ▸ hs)) hE
    exact ⟨_, rfl, hs⟩

/-! ### The `Language` instance -/

def Expr.toVal : Expr → Option Val
  | .val v => some v
  | _ => none

theorem Expr.toVal_eq_none {e : Expr} : Expr.toVal e = none ↔ ∀ v, e ≠ .val v := by
  constructor
  · intro h v hv; subst hv; exact Option.some_ne_none v h
  · intro h
    cases e with
    | val v => exact absurd rfl (h v)
    | _ => rfl

@[reducible] instance instLanguage : Language Expr Val PHeap Frame where
  ofVal := .val
  toVal := Expr.toVal
  fill := Frame.fill
  step := Step
  toVal_ofVal _ := rfl
  ofVal_toVal := by
    intro e v h
    cases e with
    | val w => exact congrArg _ (Option.some.inj h).symm
    | _ => simp [Expr.toVal] at h
  step_nonval := by
    intro e σ e' σ' fs h
    exact Expr.toVal_eq_none.mpr (fun v hv => Step.not_val (hv ▸ h))
  fill_nonval := by
    intro K e
    exact Expr.toVal_eq_none.mpr (fun v => Frame.fill_ne_val K e v)
  fill_step := by
    intro K e σ e' σ' fs h
    exact Step.frame K h
  fill_step_inv := by
    intro K e σ e2 σ' fs h hs
    exact step_frame_inv (Expr.toVal_eq_none.mp h) hs

macro "solve_atomic" : tactic => `(tactic|
  (intro σ e' σ' fs h
   cases Step.val_head h <;> exact ⟨rfl, Option.some_ne_none _⟩))

instance atomic_ref {a : Val} : Language.Atomic (Expr := Expr) (.ref (.val a)) :=
  ⟨rfl, by solve_atomic⟩

instance atomic_load {a : Val} : Language.Atomic (Expr := Expr) (.load (.val a)) :=
  ⟨rfl, by solve_atomic⟩

instance atomic_store {a b : Val} : Language.Atomic (Expr := Expr) (.store (.val a) (.val b)) :=
  ⟨rfl, by solve_atomic⟩

instance atomic_faa {a b : Val} : Language.Atomic (Expr := Expr) (.faa (.val a) (.val b)) :=
  ⟨rfl, by solve_atomic⟩

instance atomic_cas {a b c : Val} : Language.Atomic (Expr := Expr) (.cas (.val a) (.val b) (.val c)) :=
  ⟨rfl, by solve_atomic⟩

end Indirection

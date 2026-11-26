module

import Mathlib.Data.Nat.Notation

public section

namespace Indirection

/-# What a new language needs to provide -/

class Language (Expr : Type) (Val : outParam Type) (State : outParam Type)
    (Ctx : outParam Type) where
  ofVal : Val → Expr
  toVal : Expr → Option Val
  fill : Ctx → Expr → Expr
  step : Expr → State → Expr → State → List Expr → Prop
  toVal_ofVal : ∀ v, toVal (ofVal v) = some v
  ofVal_toVal : ∀ {e v}, toVal e = some v → ofVal v = e
  step_nonval : ∀ {e σ e' σ' fs}, step e σ e' σ' fs → toVal e = none
  fill_nonval : ∀ (K : Ctx) (e : Expr), toVal (fill K e) = none
  fill_step : ∀ (K : Ctx) {e σ e' σ' fs},
    step e σ e' σ' fs → step (fill K e) σ (fill K e') σ' fs
  fill_step_inv : ∀ (K : Ctx) {e σ e2 σ' fs},
    toVal e = none → step (fill K e) σ e2 σ' fs →
    ∃ e0, e2 = fill K e0 ∧ step e σ e0 σ' fs

namespace Language

variable {Expr Val State Ctx : Type} [Language Expr Val State Ctx]

@[expose] def reducible (e : Expr) (σ : State) : Prop :=
  ∃ e' σ' fs, step e σ e' σ' fs

theorem nonval_iff {e : Expr} :
    toVal e = none ↔ ∀ v : Val, e ≠ ofVal v := by
  constructor
  · intro h v hv
    rw [hv, toVal_ofVal] at h
    exact Option.some_ne_none v h
  · intro h
    cases hv : toVal e with
    | none => rfl
    | some v => exact absurd (ofVal_toVal hv).symm (h v)

@[expose] def fills (Ks : List Ctx) (e : Expr) : Expr := Ks.foldr fill e

theorem fills_step (Ks : List Ctx) {e : Expr} {σ : State} {e' : Expr} {σ' : State}
    {fs : List Expr} (h : step e σ e' σ' fs) :
    step (fills Ks e) σ (fills Ks e') σ' fs := by
  induction Ks with
  | nil => exact h
  | cons K Ks ih => exact fill_step K ih

theorem fills_nonval (Ks : List Ctx) {e : Expr} (h : toVal e = none) :
    toVal (fills Ks e) = none := by
  cases Ks with
  | nil => exact h
  | cons K Ks => exact fill_nonval K _

theorem fills_step_inv (Ks : List Ctx) {e : Expr} {σ : State} {e2 : Expr} {σ' : State}
    {fs : List Expr} (hnv : toVal e = none) (h : step (fills Ks e) σ e2 σ' fs) :
    ∃ e0, e2 = fills Ks e0 ∧ step e σ e0 σ' fs := by
  induction Ks generalizing e2 with
  | nil => exact ⟨e2, rfl, h⟩
  | cons K Ks ih =>
    obtain ⟨e1, rfl, h1⟩ := fill_step_inv K (fills_nonval Ks hnv) h
    obtain ⟨e0, rfl, h0⟩ := ih h1
    exact ⟨e0, rfl, h0⟩

/-- Which expressions are atomic -/
class Atomic (e : Expr) : Prop where
  nonval : toVal (Val := Val) e = none
  toval : ∀ {σ : State} {e' σ' fs}, step e σ e' σ' fs → fs = [] ∧ toVal (Val := Val) e' ≠ none

inductive PoolStep : List Expr → State → List Expr → State → Prop
  | step (ts1 ts2 : List Expr) {e σ e' σ' fs} (h : step e σ e' σ' fs) :
      PoolStep (ts1 ++ e :: ts2) σ (ts1 ++ e' :: ts2 ++ fs) σ'

inductive PoolStepsN : ℕ → List Expr → State → List Expr → State → Prop
  | zero (T : List Expr) (σ : State) : PoolStepsN 0 T σ T σ
  | succ {m : ℕ} {T : List Expr} {σ : State} {T1 : List Expr} {σ1 : State}
      {T' : List Expr} {σ' : State}
      (h : PoolStep (Val := Val) (Ctx := Ctx) T σ T1 σ1)
      (hrest : PoolStepsN m T1 σ1 T' σ') :
      PoolStepsN (m + 1) T σ T' σ'

/-- `e` takes a pure (heap-unchanged), deterministic step to `e'` -/
class PureCtx {Expr Val State Ctx : Type} [Language Expr Val State Ctx]
    (e : Expr) (e' : outParam Expr) : Prop where
  step : ∀ σ : State, Language.step e σ e' σ []
  det : ∀ (σ : State) e2 σ' fs, Language.step e σ e2 σ' fs → e2 = e' ∧ σ' = σ ∧ fs = []

namespace PureCtx

variable {Expr Val State Ctx : Type} [Language Expr Val State Ctx]

theorem nonval [Inhabited State] (e e' : Expr) [h : PureCtx e e'] :
    Language.toVal e = none :=
  Language.step_nonval (h.step default)

/-- Frame closure -/
theorem frame [Inhabited State] (K : Ctx) {e e' : Expr} [h : PureCtx e e'] :
    PureCtx (Language.fill K e) (Language.fill K e') where
  step σ := Language.fill_step K (h.step σ)
  det σ e2 σ' fs hstep := by
    obtain ⟨e0, rfl, hs⟩ := Language.fill_step_inv K (nonval e e') hstep
    obtain ⟨rfl, rfl, rfl⟩ := h.det σ e0 σ' fs hs
    exact ⟨rfl, rfl, rfl⟩

end PureCtx

end Language

end Indirection

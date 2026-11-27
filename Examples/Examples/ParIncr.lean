import Examples.More.ConfigTokens
import Indirection.ProgramLogic.HeapLang.Tactics
import Sep.Reordering

set_option pp.fieldNotation false

open scoped Classical
open scoped SepLogic
open scoped Indirection.LangNotation SepNotation

namespace Indirection
open Generic

section

universe u v

/-! # Parallel increment -/

abbrev WInc : Type → Type := RASumF (ConstRA Config) (BaseCell Val)

/-- `incr l = let x = !l in l := x + 1`. -/
def incr (l : Loc) : Expr :=
  letₑ "n" := !l in (l ← #"n" +ₑ 1)

/-! A three-state protocol:

state 1              state 2                   state 3
ℓ ↦ n  ∗  S    →    ℓ ↦ n+1  ∗  F ∗ ½    →    ℓ ↦ n+2  ∗  F ∗ 1

The fraction gives an upper bound while held.
The token gives a lower bound. -/

/-- State 1: nobody has incremented yet. -/
def st1 (l γ1 : Loc) (nn : ℤ) : HPred WInc :=
  l ↦ᵥ .int nn ∗ ownSF γ1 .s

/-- State 2: one increment done; the invariant holds part of the fraction. -/
def st2 (l γ1 γ2 : Loc) (nn : ℤ) : HPred WInc :=
  l ↦ᵥ .int (nn + 1) ∗ ownSF γ1 .f ∗ ownFrac γ2 half

/-- State 3: both increments done; the invariant holds the whole fraction. -/
def st3 (l γ1 γ2 : Loc) (nn : ℤ) : HPred WInc :=
  l ↦ᵥ .int (nn + 2) ∗ ownSF γ1 .f ∗ ownFrac γ2 Frac.one

/-- The protocol invariant is a disjunction of three states. -/
def incrInv (l γ1 γ2 : Loc) (nn : ℤ) : HPred WInc :=
  st1 l γ1 nn ∨ₕ st2 l γ1 γ2 nn ∨ₕ st3 l γ1 γ2 nn

instance timeless_incrInv {l γ1 γ2 : Loc} {nn : ℤ} :
    Timeless (incrInv l γ1 γ2 nn) := by
  rw [incrInv, st1, st2, st3]; infer_instance

section IncrSpec

/-- The knowledge a single `incr` thread carries out of its `load`. Either it read
the base value `nn` (nothing else known), or it read `nn+1` and, since that state
is `F`, it kept a duplicated finish token. -/
def incrLK (γ1 : Loc) (nn : ℤ) (w : Val) : HPred WInc :=
  ⌜w = .int nn⌝ ∨ₕ (⌜w = .int (nn + 1)⌝ ∗ ownSF γ1 .f)

/-- Fold the base state (`S`) into the invariant. -/
theorem incrInv_intro1 {l γ1 γ2 : Loc} {nn : ℤ} :
    (l ↦ᵥ .int nn ∗ ownSF γ1 .s) ⊢ incrInv l γ1 γ2 nn := by
  rw [incrInv, st1]
  grw [← HPred.or_intro_l]; exact HPred.or_intro_l

/-- Fold the half-fraction state into the invariant. -/
theorem incrInv_intro2 {l γ1 γ2 : Loc} {nn : ℤ} :
    (l ↦ᵥ .int (nn + 1) ∗ ownSF γ1 .f ∗ ownFrac γ2 half) ⊢ incrInv l γ1 γ2 nn := by
  rw [incrInv, st2]
  grw [← HPred.or_intro_l]; exact HPred.or_intro_r

/-- Fold the whole-fraction state into the invariant. -/
theorem incrInv_intro3 {l γ1 γ2 : Loc} {nn : ℤ} :
    (l ↦ᵥ .int (nn + 2) ∗ ownSF γ1 .f ∗ ownFrac γ2 Frac.one) ⊢ incrInv l γ1 γ2 nn := by
  rw [incrInv, st3]
  exact HPred.or_intro_r

/-- State 3 clashes with a thread's own half: `1 · 1/2` is invalid. -/
theorem st3_half_bot {l γ1 γ2 : Loc} {nn : ℤ} :
    (st3 l γ1 γ2 nn ∗ ownFrac γ2 half) ⊢ |==> (Falseₕ : HPred WInc) := by
  rw [st3]
  grw [← bupd_false_absorb (ownFrac_one_half_bot (γ := γ2))]; xsimpl

/-- State 1 clashes with a held finish token: `S · F` is invalid. -/
theorem st1_f_bot {l γ1 : Loc} {nn : ℤ} :
    (st1 l γ1 nn ∗ ownSF γ1 .f) ⊢ |==> (Falseₕ : HPred WInc) := by
  rw [st1]
  grw [← bupd_false_absorb (ownSF_s_f_bot (γ := γ1))]; xsimpl

/-- The ghost half of the `st1 → st2` transition -/
theorem trans_12 {l γ1 γ2 : Loc} {nn : ℤ} :
    (st1 l γ1 nn ∗ ownFrac γ2 half) ⊢
      |==> ((l ↦ᵥ .int nn ∗ (ownSF γ1 .f ∗ ownSF γ1 .f)) ∗ ownFrac γ2 half) := by
  rw [st1]
  grw [ownSF_update, bupd_mono ownSF_f_dup.1]
  grw [sepStar_mono sepStar_bupd_frame_l entails_refl]; exact bupd_frame_r

/-- Open the protocol invariant around one atomic step -/
theorem hoare_incrInv_cases {l γ1 γ2 ι : Loc} {nn : ℤ} {P : HPred WInc} {e : Expr}
    [Atomic e] {Q : Val → HPred WInc}
    (h1 : (emp : HPred WInc) ⊢
      hoare (st1 l γ1 nn ∗ P) e (fun w => incrInv l γ1 γ2 nn ∗ Q w) (⊤ \ {ι}))
    (h2 : (emp : HPred WInc) ⊢
      hoare (st2 l γ1 γ2 nn ∗ P) e (fun w => incrInv l γ1 γ2 nn ∗ Q w) (⊤ \ {ι}))
    (h3 : (emp : HPred WInc) ⊢
      hoare (st3 l γ1 γ2 nn ∗ P) e (fun w => incrInv l γ1 γ2 nn ∗ Q w) (⊤ \ {ι})) :
    (emp : HPred WInc) ⊢ {{inv ι (incrInv l γ1 γ2 nn) ∗ P}} e {{w. Q w}} := by
  grw [← hoare_inv_open_l (Mask.mem_top _), ← hoare_pre_later_l,
    ← hoare_post (fun v => sepStar_mono (HPred.later_intro) entails_refl)]
  nth_rw 1 [incrInv]
  rw [sepStar_or_r, sepStar_or_r]
  exact hoare_or (hoare_or h1 h2) h3

/-- The base read establishes `incrLK`'s left disjunct -/
theorem incrLK_base {γ1 : Loc} {nn : ℤ} :
    (emp : HPred WInc) ⊢ incrLK γ1 nn (.int nn) := by
  rw [incrLK]
  grw [← HPred.or_intro_l]; exact HPred.prop_intro rfl

/-- The advanced read establishes `incrLK`'s right disjunct, keeping the `F` token -/
theorem incrLK_step {γ1 : Loc} {nn : ℤ} :
    (ownSF γ1 .f) ⊢ incrLK γ1 nn (.int (nn + 1)) := by
  rw [incrLK]
  grw [← HPred.or_intro_r]; exact sepConj_pure_intro_l rfl entails_refl

/-! ### Atomic operations through the invariant -/

/-- Load, opening the increment invariant -/
theorem incr_load_spec {l γ1 γ2 ι : Loc} {nn : ℤ} :
    (emp : HPred _) ⊢ {{inv ι (incrInv l γ1 γ2 nn) ∗ ownFrac γ2 half}}
      (!l)
      {{w. ownFrac γ2 half ∗ incrLK γ1 nn w}} := by
  apply hoare_incrInv_cases
  · -- state 1: read `nn`; record the base knowledge, close state 1 unchanged
    rw [st1]
    hoare_frame hoare_load; intro v
    sl_pull ⌜_⌝; apply sepConj_pure_elim_l; intro rfl
    -- incrInv_intro1 chooses which disjunct closes the invariant
    grw [← incrInv_intro1, ← incrLK_base (γ1 := γ1)]
    xsimpl
  · -- state 2: read `nn+1`; duplicate the `F` token, close state 2 unchanged
    rw [st2]
    hoare_frame hoare_load; intro v
    sl_pull ⌜_⌝; apply sepConj_pure_elim_l; intro rfl
    grw [ownSF_f_dup.1]
    grw [← incrInv_intro2, ← incrLK_step (nn := nn)]
    xsimpl
  · -- state 3: excluded by the extra half
    exact hoare_absurd st3_half_bot

/-- Store from the base read (A) -/
theorem incr_store_A {l γ1 γ2 ι : Loc} {nn : ℤ} :
    (emp : HPred _) ⊢ {{inv ι (incrInv l γ1 γ2 nn) ∗ ownFrac γ2 half}}
      (l ← (nn + 1 : ℤ)) {{_w. ownSF γ1 .f}} := by
  apply hoare_incrInv_cases
  · -- state 1: complete the increment via the ghost `st1 → st2` transition,
    -- deposit the half, keep a duplicated `F`
    apply hoare_pre_bupd trans_12
    hoare_frame hoare_store; intro v
    sl_pull ⌜_⌝; apply sepConj_pure_elim_l; intro rfl
    grw [← incrInv_intro2]
    xsimpl
  · -- state 2 (partner completed): stale re-write, shed the redundant half
    rw [st2]
    nth_grw 1 [ownSF_f_dup.1]
    hoare_frame hoare_store; intro v
    sl_pull ⌜_⌝; apply sepConj_pure_elim_l; intro rfl
    sl_perm (l ↦ᵥ .int (nn + 1) ∗ ownSF γ1 .f ∗ ownFrac γ2 half) ∗
      ((ownSF γ1 .f ∗ ownFrac γ2 half) ∗ emp)
    grw [← incrInv_intro2]
    xsimpl
  · -- state 3: excluded by the extra half
    exact hoare_absurd st3_half_bot


/-- Store from the advanced read (B) -/
theorem incr_store_B {l γ1 γ2 ι : Loc} {nn : ℤ} :
    (emp : HPred _) ⊢ {{(inv ι (incrInv l γ1 γ2 nn) ∗ ownFrac γ2 half) ∗ ownSF γ1 .f}}
      (l ← (nn + 2 : ℤ)) {{_w. ownSF γ1 .f}} := by
  sl_pull (inv ι _)
  apply hoare_incrInv_cases
  · -- state 1: impossible, the held `F` clashes with `S`
    exact hoare_absurd (by grw [← bupd_false_absorb st1_f_bot]; xsimpl)
  · -- state 2: complete the second increment, combine the halves to the whole
    rw [st2]
    hoare_frame hoare_store; intro v
    sl_pull ⌜_⌝; apply sepConj_pure_elim_l; intro rfl
    grw [← incrInv_intro3, ← ownFrac_half.2]
    xsimpl
  · -- state 3: excluded by the extra half
    exact hoare_absurd (by grw [← bupd_false_absorb st3_half_bot]; xsimpl)


/-- per-thread increment specification -/
theorem incr_spec {l γ1 γ2 ι : Loc} {n : ℤ} :
    (emp : HPred _) ⊢ {{inv ι (incrInv l γ1 γ2 n) ∗ ownFrac γ2 half}}
    (incr l)
    {{_w. ownSF γ1 .f}} := by
  rw [incr]
  grw [ownInv_dup]
  apply hoare_bind
  case h1 =>
    hoare_frame (incr_load_spec (ι := ι))
    intro v; rfl
  intro w; norm_subst
  sl_perm (inv ι (incrInv l γ1 γ2 n) ∗ ownFrac γ2 half) ∗ incrLK γ1 n _
  rw [incrLK]
  rw [sepStar_or_l]
  apply hoare_or
  · -- read `nn`: store `nn+1` from state `A`
    sl_pull ⌜_⌝
    apply hoare_pure_sep_l; intro rfl
    hoare_pures
    exact incr_store_A
  · -- read `nn+1`: keep the `F` token, store `nn+2` from state `B`
    sl_perm ⌜_⌝ ∗ ((_ ∗ _) ∗ _)
    apply hoare_pure_sep_l; intro rfl
    hoare_pures
    have he : (n : ℤ) + 1 + 1 = n + 2 := by ring
    rw [he]
    exact incr_store_B

def parProg (l : Loc) : Expr :=
  incr l || (incr l ;; !l)

theorem incr_load_final {l γ1 γ2 ι : Loc} {n : ℤ} :
    (emp : HPred _) ⊢ {{inv ι (incrInv l γ1 γ2 n) ∗ ownSF γ1 .f}}
      (!l)
      {{w. prop (w = .int (n + 1)) ∨ₕ prop (w = .int (n + 2))}} := by
  apply hoare_incrInv_cases
  · -- state 1: impossible, the held `F` clashes with `S`
    exact hoare_absurd st1_f_bot
  · -- state 2: value `n+1`
    rw [st2]
    hoare_frame hoare_load; intro v
    sl_pull ⌜_⌝; apply sepConj_pure_elim_l; intro rfl
    grw [← incrInv_intro2, ← HPred.or_intro_l,
      ← HPred.prop_intro (P := ownSF γ1 .f) rfl]
    xsimpl
  · -- state 3: value `n+2`
    rw [st3]
    hoare_frame hoare_load; intro v
    sl_pull ⌜_⌝; apply sepConj_pure_elim_l; intro rfl
    grw [← incrInv_intro3, ← HPred.or_intro_r,
      ← HPred.prop_intro (P := ownSF γ1 .f) rfl]
    xsimpl


theorem parallel_incr_spec {l : Loc} {n : ℤ} :
    emp ⊢ hoare (l ↦ᵥ .int n : HPred WInc)
      (parProg l)
      (fun w => prop (w = .int (n + 1)) ∨ₕ prop (w = .int (n + 2))) := by
  apply hoare_pre_bupd
    (P' := l ↦ᵥ .int n ∗ (∃ₛ γ1, ∃ₛ γ2, ownSF γ1 .s ∗ ownFrac γ2 Frac.one))
  case hP =>
    nth_grw 1 [sepStar_emp_r_mpr (P := l ↦ᵥ (.int n : Val))]
    grw [ownSF_ownFrac_alloc]
    exact bupd_frame_l
  grw [sepStar_ex_l]; apply hoare_ex; intro γ1
  grw [sepStar_ex_l]; apply hoare_ex; intro γ2
  rw [parProg]
  -- split the whole observation fraction into the two per-thread halves
  grw [ownFrac_half.1]
  sl_perm (l ↦ᵥ .int n ∗ ownSF γ1 .s) ∗ (ownFrac γ2 half ∗ ownFrac γ2 half)
  -- fold the invariant's first disjunct and guard it for allocation
  grw [incrInv_intro1 (γ2 := γ2)]
  grw [HPred.later_intro (P := incrInv l γ1 γ2 n)]
  apply hoare_inv_alloc_l; intro ι
  -- repack before fork
  grw [ownInv_dup]
  sl_perm (inv ι (incrInv l γ1 γ2 n) ∗ ownFrac γ2 half) ∗
    (inv ι (incrInv l γ1 γ2 n) ∗ ownFrac γ2 half)
  apply hoare_fork_bind
  · -- forked thread: run `incr` to the trivial post
    hoare_frame incr_spec
    intro; apply HPred.true_intro
  · -- main thread: `incr ℓ ;; !ℓ`
    norm_subst
    grw [ownInv_dup]
    apply hoare_bind
    case h1 =>
      hoare_frame incr_spec
      intro v; rfl
    intro w; norm_subst
    hoare_frame incr_load_final
    intro w
    xsimpl

end IncrSpec

end

end Indirection

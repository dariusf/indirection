import Examples.ParIncr
import Indirection.ProgramLogic.HeapLang.Tactics

set_option pp.fieldNotation false

open scoped SepLogic
open scoped Indirection.LangNotation SepNotation

namespace Indirection
open Generic

section

/-! ## Example 8.4, *Lecture Notes on Iris*.

`incr ℓ || (incr ℓ ;; !ℓ)` returns some value `≥ n`, using the invariant `∃m. m ≥ n ∧ ℓ ↦ m`. -/

variable {M : Type → Type} [∀ P, RA (M P)]
  [StdRA M] -- No other ghost state required

def lbInv (l : Loc) (n : ℤ) : HPred M :=
  ∃ₛ m, l ↦ᵥ .int m ∗ ⌜n ≤ m⌝

instance timeless_lbInv {l : Loc} {n : ℤ} : Timeless (lbInv (M := M) l n) := by
  rw [lbInv]; infer_instance

section LBSpec

theorem lbInv_intro {l : Loc} {n m : ℤ} (hm : n ≤ m) :
    (l ↦ᵥ .int m : HPred M) ⊢ lbInv l n := by
  rw [lbInv]; xsimpl

theorem lbInv_load_open {l : Loc} {n : ℤ} {E : Mask} :
    (emp : HPred M) ⊢ hoare (▷ lbInv l n) (!l)
      (fun w => (▷ lbInv l n) ∗ ⌜∃ m : ℤ, w = .int m ∧ n ≤ m⌝) E := by
  grw [← hoare_pre_later]
  nth_rw 1 [lbInv]
  apply hoare_ex; intro m
  sl_pull ⌜_⌝ (occs := 1)
  apply hoare_pure_sep_l; intro hm
  hoare_frame hoare_load; intro w
  sl_pull ⌜w = _⌝; apply sepConj_pure_elim_l; intro rfl
  grw [← HPred.later_intro (P := lbInv l n), lbInv_intro hm]
  xsimpl
  exact ⟨m, rfl, hm⟩

section Unital

theorem load_lb_spec_at {l ι : Loc} {E : Mask} (hι : ι ∈ E) {n : ℤ} :
    (emp : HPred M) ⊢ hoare (inv ι (lbInv l n)) (!l)
      (fun w => ⌜∃ m : ℤ, w = .int m ∧ n ≤ m⌝) E := by
  grw [← hoare_inv_open hι]; exact lbInv_load_open

theorem lbInv_store_open {l : Loc} {n j : ℤ} {E : Mask} (hj : n ≤ j) :
    (emp : HPred M) ⊢ hoare (▷ lbInv l n) (l ← ↑j)
      (fun _ => (▷ lbInv l n) ∗ emp) E := by
  grw [← hoare_pre_later]
  nth_rw 1 [lbInv]
  apply hoare_ex; intro m
  grw [← hoare_pre (entails_of_eq (by sep_ac))]
  apply hoare_pure_sep_l; intro _
  hoare_frame hoare_store; intro _
  sl_pull ⌜_⌝; apply sepConj_pure_elim_l; intro _
  grw [← HPred.later_intro (P := lbInv l n), lbInv_intro hj]
  rfl

theorem store_lb_spec_at {l ι : Loc} {E : Mask} (hι : ι ∈ E) {n j : ℤ} (hj : n ≤ j) :
    (emp : HPred M) ⊢ hoare (inv ι (lbInv l n)) (l ← ↑j) (fun _ => emp) E := by
  grw [← hoare_inv_open hι]; exact lbInv_store_open hj

-- incr preserves the invariant
theorem incr_preserves_lb {l ι : Loc} {n : ℤ} :
    (emp : HPred M) ⊢ {{inv ι (lbInv l n)}} (incr l) {{_w. Trueₕ}} := by
  rw [incr]
  grw [ownInv_dup]
  apply hoare_bind
  case h1 =>
    hoare_frame (load_lb_spec_at (Mask.mem_top ι))
    intro v; rfl
  intro w; norm_subst
  apply hoare_pure_sep_l; rintro ⟨m, rfl, hm⟩
  hoare_pures
  hoare_frame (store_lb_spec_at (n := n) (j := m + 1) (Mask.mem_top ι) (by omega))
  intro v; exact HPred.true_intro

theorem parallel_incr_lb_spec {l : Loc} {n : ℤ} :
    (emp : HPred _) ⊢ hoare (l ↦ᵥ .int n : HPred M)
      (parProg l)
      (fun w => prop (∃ m : ℤ, w = .int m ∧ n ≤ m)) := by
  rw [parProg]
  grw [lbInv_intro (le_refl n)]
  grw [HPred.later_intro (P := lbInv l n)]
  apply hoare_inv_alloc; intro ι
  grw [ownInv_dup]
  apply hoare_fork_bind
  · -- the forked thread. we just have to show that incr preserves the invariant
    exact incr_preserves_lb
  · -- the main thread
    norm_subst
    -- duplicate inv, as it is consumed by incr_preserves_lb
    grw [ownInv_dup]
    apply hoare_bind
    case h1 =>
      hoare_frame incr_preserves_lb
      intro v; rfl
    intro v; norm_subst
    -- open the invariant to get the value, and read the bound off the post
    hoare_frame (load_lb_spec_at (n := n) (Mask.mem_top ι))
    intro w; apply sepConj_pure_elim_l; intro h; exact HPred.prop_intro h

end Unital

end LBSpec

end

end Indirection

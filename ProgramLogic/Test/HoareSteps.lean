import Indirection.ProgramLogic.HeapLang.Tactics

set_option pp.fieldNotation false

open scoped Classical
open scoped SepLogic
open scoped Indirection.LangNotation SepNotation

/-! # Symbolic execution -/

namespace Indirection
open Generic

section HoareStepsTest
variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

/-! ## Straight-line execution -/

example {l : Loc} :
    (emp : HPred M) ⊢
      {{l ↦ᵥ (0 : ℤ)}} (l ← (1 +ₑ 2) ;; fstₑ ⟨!l, 7⟩ₑ) {{r. ⌜r = (3 : ℤ)⌝ ∗ l ↦ᵥ (3 : ℤ)}} := by
  hoare_pures
  apply hoare_bind (h1 := hoare_store); intro r; norm_subst
  apply hoare_pure_sep_l; intro rfl
  apply hoare_bind_ctx (F := .fstK)
    (R := fun w => ⌜w = ⟨((1 + 2 : ℤ) : Val), ((7 : ℤ) : Val)⟩ᵥ⌝ ∗ l ↦ᵥ (1 + 2 : ℤ))
  case h1 =>
    apply hoare_bind_ctx (F := .pairL _) (h1 := hoare_load); intro r; simp only [Frame.fill]
    apply hoare_pure_sep_l; intro rfl
    hoare_pures
    hoare_frame hoare_val; intro w; xsimpl
  intro r; simp only [Frame.fill]
  apply hoare_pure_sep_l; intro rfl
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; intro rfl
  xsimpl; norm_num

example {l : Loc} :
    (emp : HPred M) ⊢
      {{l ↦ᵥ (1 : ℤ)}} (caseₑ (inlₑ (2 : ℤ)) of inl "x" ⇒ (l ← #"x") | inr "x" ⇒ (l ← 9))
        {{_r. l ↦ᵥ (2 : ℤ)}} := by
  hoare_pures
  grw [← hoare_post fun _ => sepConj_pure_elim_l fun _ => entails_refl]
  exact hoare_store

/-! ## A non-`let` evaluation context -/

example {l : Loc} :
    (emp : HPred M) ⊢ {{l ↦ᵥ (2 : ℤ)}} ((!l) +ₑ 1) {{r. ⌜r = (3 : ℤ)⌝ ∗ l ↦ᵥ (2 : ℤ)}} := by
  apply hoare_bind_ctx (F := .addL _) (h1 := hoare_load); intro r; simp only [Frame.fill]
  apply hoare_pure_sep_l; intro rfl
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; intro rfl
  xsimpl; norm_num

/-! ## A specification for a program built by a `def` -/

def incr (l : Loc) : Expr := (letₑ "n" := !l in l ← (#"n" +ₑ 1))

theorem incr_spec {l : Loc} {n : ℤ} :
    (emp : HPred M) ⊢ {{l ↦ᵥ n}} (incr l) {{_r. l ↦ᵥ (n + 1 : ℤ)}} := by
  rw [incr]
  apply hoare_bind (h1 := hoare_load); intro r; norm_subst
  apply hoare_pure_sep_l; intro rfl
  hoare_pures
  grw [← hoare_post fun _ => sepConj_pure_elim_l fun _ => entails_refl]
  exact hoare_store

example {l : Loc} :
    (emp : HPred M) ⊢ {{l ↦ᵥ (0 : ℤ)}} (incr l ;; incr l) {{_r. l ↦ᵥ (0 + 1 + 1 : ℤ)}} := by
  apply hoare_bind (h1 := incr_spec); intro r; norm_subst
  exact incr_spec

/-! ## An invariant opened mid-run -/

example {l l2 ι : Loc} {v w : Val} :
    (emp : HPred M) ⊢
      {{inv ι (l ↦ᵥ v) ∗ l2 ↦ᵥ w}} ((0 +ₑ 0) ;; !l) {{r. ⌜r = v⌝ ∗ l2 ↦ᵥ w}} := by
  hoare_pures
  grw [← hoare_inv_open_l (Mask.mem_top _), ← hoare_pre_later_l]
  hoare_frame hoare_load; intro r
  grw [← HPred.later_intro]
  xsimpl

/-! ## Recursive calls -/

example {A : Type} {Pf : A → HPred M} {ef : A → Expr} {Φ : A → Val → HPred M} (x : A) :
    (emp : HPred M) ⊢
      {{(∀ₕ y. hoare (Pf y) (ef y) (Φ y)) ∗ Pf x}} (ef x) {{v. Φ x v}} := by
  exact hoare_loeb_apply x

/-! ## `hoare_step` -/

example {l : Loc} :
    (emp : HPred M) ⊢ {{l ↦ᵥ (2 : ℤ)}} ((!l) +ₑ 1) {{r. ⌜r = (3 : ℤ)⌝ ∗ l ↦ᵥ (2 : ℤ)}} := by
  hoare_step
  hoare_step
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; intro rfl
  xsimpl; norm_num

example {l : Loc} :
    (emp : HPred M) ⊢
      {{l ↦ᵥ (0 : ℤ)}} (l ← ((!l) +ₑ 1) ;; !l) {{r. ⌜r = (1 : ℤ)⌝ ∗ l ↦ᵥ (1 : ℤ)}} := by
  hoare_steps
  intro w; xsimpl

end HoareStepsTest

end Indirection

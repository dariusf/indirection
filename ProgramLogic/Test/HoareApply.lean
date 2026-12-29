import Indirection.ProgramLogic.HeapLang.Tactics

set_option pp.fieldNotation false

open scoped Classical
open scoped Indirection.LangNotation SepNotation

/-! # Applying a specification, explicitly -/

namespace Indirection
open Generic

section

section HoareApplyTest
variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

/-! ## Direct application, frame inferred -/

example {l1 l2 : Loc} {v w : Val} :
    ⊢ {{l1 ↦ᵥ v ∗ l2 ↦ᵥ w}} [e| !~l1] {{_r. l1 ↦ᵥ v ∗ l2 ↦ᵥ w}} := by
  hoare_frame hoare_load; intro r
  xsimpl

example {l1 l2 : Loc} {v w : Val} :
    ⊢ {{l1 ↦ᵥ v ∗ l2 ↦ᵥ w}} [e| !~l1] {{_r. l1 ↦ᵥ v}} := by
  hoare_frame hoare_load; intro r
  xsimpl

example {l : Loc} {v : Val} :
    ⊢ {{l ↦ᵥ v}} [e| !~l] {{_r. l ↦ᵥ v}} := by
  hoare_frame hoare_load; intro r
  xsimpl

/-! ## Bind insertion -/

example {l : Loc} {v : Val} :
    ⊢ {{l ↦ᵥ v}} [e| !~l; ~l := 1] {{_r. l ↦ᵥ (1 : ℤ)}} := by
  apply hoare_bind (h1 := hoare_load)
  intro r; norm_subst
  apply hoare_pure_sep_l; intro rfl
  grw [← hoare_post fun _ => sepConj_pure_elim_l fun _ => entails_refl]
  exact hoare_store

/-! ## The posted value -/

example {l : Loc} {v : Val} :
    ⊢ {{l ↦ᵥ v}} [e| ~l := 1] {{_r. l ↦ᵥ (1 : ℤ)}} := by
  grw [← hoare_post fun _ => sepConj_pure_elim_l fun _ => entails_refl]
  exact hoare_store

/-! ## Atomic specifications, applied by name -/

example {l : Loc} {v : Val} :
    ⊢ {{l ↦ᵥ v}} [e| !~l] {{_r. l ↦ᵥ v}} := by
  grw [← hoare_post fun _ => sepConj_pure_elim_l fun _ => entails_refl]
  exact hoare_load

example {l : Loc} {n m : ℤ} :
    ⊢ {{l ↦ᵥ n}} [e| FAA(~l, ~m)]
      {{_r. l ↦ᵥ (n + m)}} := by
  grw [← hoare_post fun _ => sepConj_pure_elim_l fun _ => entails_refl]
  exact hoare_faa

/-! ## ▷-stripping and a smaller mask -/

example {l ι : Loc} {v : Val} {E : Mask} :
    ⊢ {{▷ (l ↦ᵥ v)}} [e| !~l] {{r. (▷ (l ↦ᵥ v)) ∗ ⌜r = v⌝}} @ (E \ {ι}) := by
  grw [← hoare_pre_later]
  hoare_frame hoare_load; intro r
  grw [← HPred.later_intro]
  xsimpl

/-! ## Opening an invariant -/

example {l l2 ι : Loc} {v w : Val} :
    ⊢ {{inv ι (l ↦ᵥ v) ∗ l2 ↦ᵥ w}} [e| !~l] {{r. ⌜r = v⌝ ∗ l2 ↦ᵥ w}} := by
  grw [← hoare_inv_open_l (Mask.mem_top _), ← hoare_pre_later_l]
  hoare_frame hoare_load; intro r
  grw [← HPred.later_intro]
  xsimpl

/-! ## Updates in the postcondition -/

example {l1 l2 : Loc} {v w : Val} :
    ⊢ {{l1 ↦ᵥ v ∗ l2 ↦ᵥ w}} [e| !~l1] {{_r. l1 ↦ᵥ v ∗ l2 ↦ᵥ w}} := by
  hoare_frame_fupd hoare_load; intro r
  grw [← fupd_intro]
  xsimpl

example :
    ⊢ {{(emp : HPred M)}} [e| ref 0]
      {{r. ∃ₛ l, ⌜r = .loc l⌝ ∗ ∃ₛ ι, inv ι (l ↦ᵥ (0 : ℤ))}} := by
  hoare_frame_fupd hoare_ref; intro r
  apply ex_sep_elim; intro l
  grw [← HPred.ex_intro l]
  rw [sepConj_assoc]; apply sepConj_pure_elim_l; intro hr
  grw [← sepConj_pure_intro_l hr entails_refl, ← ownInv_alloc, ← HPred.later_intro]
  xsimpl

end HoareApplyTest

end

end Indirection

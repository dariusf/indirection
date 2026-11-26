module

import Indirection.ProgramLogic.Logic.Own
public import Indirection.ProgramLogic.GhostState

public section

open scoped Classical
open scoped SepLogic

namespace Indirection

/-! # Ghost state library for Mask

Ownership of an Mask, with Mask laws as proof rules.
-/

section MaskTokens

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M] [InG M MaskF]

def ownMask (γ : Loc) (E : Mask) : HPred M := own γ (DisjMask.mask E)

variable {γ : Loc} {E E1 E2 : Mask}

theorem ownMask_combine (h : Mask.Disj E1 E2) :
    (ownMask (M := M) γ E1 ∗ ownMask γ E2) ⊢ ownMask γ (E1 ∪ E2) := by
  unfold ownMask
  grw [entails_of_eq own_op.symm]
  rw [DisjMask.op_mask_disj h]

theorem ownMask_op_disj :
    (ownMask (M := M) γ E1 ∗ ownMask γ E2) ⊢
      |==> (⌜Mask.Disj E1 E2⌝ ∗ ownMask γ (E1 ∪ E2)) := by
  unfold ownMask
  grw [own_op_valid, ← bupd_intro]
  rintro k ⟨h1, h2, hj, hv, ho⟩
  have hd : Mask.Disj E1 E2 := DisjMask.valid_op_iff.mp hv
  exact ⟨h1, h2, hj, hd, by rwa [DisjMask.op_mask_disj hd] at ho⟩

theorem ownMask_singleton_twice {ι : Loc} :
    (ownMask (M := M) γ {ι} ∗ ownMask γ {ι}) ⊢ |==> (Falseₕ : HPred M) :=
  own_op_invalid (mt DisjMask.valid_op_iff.mp (Mask.disj_singleton_self ι))

theorem ownMask_singleton_twice_elim {ι : Loc} {X Y : HPred M} :
    ((ownMask (M := M) γ {ι} ∗ ownMask γ {ι}) ∗ X) ⊢ |==> Y :=
  (bupd_false_absorb ownMask_singleton_twice).trans (bupd_mono HPred.false_elim)

theorem ownMask_split (h : Mask.Disj E1 E2) :
    ownMask (M := M) γ (E1 ∪ E2) ⊢ (ownMask γ E1 ∗ ownMask γ E2) := by
  rw [ownMask, ← DisjMask.op_mask_disj h]
  exact entails_of_eq own_op

theorem ownMask_split_singleton {ι : Loc} (h : ι ∈ E) :
    ownMask (M := M) γ E ⊢ (ownMask γ (E \ {ι}) ∗ ownMask γ {ι}) := by
  have hs := ownMask_split (M := M) (γ := γ) (Mask.disj_sdiff_singleton E ι)
  rwa [Mask.sdiff_union_of_mem h] at hs

theorem ownMask_combine_singleton {ι : Loc} (h : ι ∈ E) :
    (ownMask (M := M) γ (E \ {ι}) ∗ ownMask γ {ι}) ⊢ ownMask γ E := by
  have hc := ownMask_combine (M := M) (γ := γ) (Mask.disj_sdiff_singleton E ι)
  rwa [Mask.sdiff_union_of_mem h] at hc

theorem ownMask_alloc : (emp : HPred M) ⊢ |==> (∃ₛ γ, ownMask γ E) :=
  own_alloc (DisjMask.valid_mask E)

end MaskTokens

end Indirection

module

public import Indirection.ProgramLogic.Logic.Fupd

public section

open scoped Classical
open scoped SepLogic

namespace Indirection

section Fupd
variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M] [InG M InvF] [InG M RegF] [InG M MaskF]
variable {E E1 E2 : Mask} {P Q : HPred M} {ι ι1 ι2 : Loc}

example : (|={E1,E2}=> |==> P) ⊢ |={E1,E2}=> P := by
  grw [bupd_fupd]; exact fupd_trans

example (hι : ι ∈ E) : ownInv (M := M) ι P ⊢ |={E}=> emp := by
  grw [ownInv_acc hι]
  refine entails_trans (fupd_mono wand_elim_r) ?_
  exact fupd_trans

theorem two_invariants_open (hne : ι1 ≠ ι2) (h1 : ι1 ∈ E) (h2 : ι2 ∈ E) :
    ((ownInv (M := M) ι1 P ∗ ownInv ι2 Q)) ⊢
      |={E, (E \ {ι1}) \ {ι2}}=>
        (((▷ Q) ∗ ((▷ Q) -∗ |={(E \ {ι1}) \ {ι2}, E \ {ι1}}=> emp)) ∗
          ((▷ P) ∗ ((▷ P) -∗ |={E \ {ι1}, E}=> emp))) := by
  have h2' : ι2 ∈ E \ {ι1} := Mask.mem_sdiff.mpr ⟨h2, fun h => hne (Mask.mem_singleton_iff.mp h).symm⟩
  grw [ownInv_acc h1]
  grw [fupd_frame_r, ownInv_acc h2']
  rw [SepLogic.star_comm]
  grw [fupd_frame_r]
  exact fupd_trans

end Fupd

end Indirection

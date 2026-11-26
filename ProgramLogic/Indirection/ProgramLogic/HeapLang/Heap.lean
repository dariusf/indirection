module

import Indirection.ProgramLogic.Heap
public import Indirection.ProgramLogic.Wp

public section

open scoped SepLogic

namespace Indirection

variable {V : Type} {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M] [InG M (HeapF V)]

instance instStateInterp : StateInterp (RAMap Loc (Ex V)) M :=
  ⟨fun σ => mapAuth γheap σ⟩

theorem stInterp_eq {σ : RAMap Loc (Ex V)} :
    (stInterp σ : HPred M) = mapAuth γheap σ := rfl

end Indirection

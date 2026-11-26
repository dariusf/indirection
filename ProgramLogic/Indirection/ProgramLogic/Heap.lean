module

public import Indirection.ProgramLogic.Logic.GhostMap
import Indirection.ProgramLogic.GhostState

public section

open scoped SepLogic

namespace Indirection

/-# The concrete heap -/

variable {V : Type} {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M] [InG M (HeapF V)]

/-- The points-to assertion -/
def ptsto (l : Loc) (v : V) : HPred M :=
  mapFrag γheap l (Ex.ex v)

instance timeless_ptsto {l : Loc} {v : V} : Timeless (ptsto (M := M) l v) :=
  timeless_mapFrag

def ownHeap (g : AuthMap Loc (Ex V)) : HPred M := own γheap g

theorem ptsto_agree {σ : RAMap Loc (Ex V)} {l : Loc} {v : V} :
    (mapAuth (M := M) γheap σ ∗ ptsto l v) ⊢ ⌜σ.lookup l = some (Ex.ex v)⌝ :=
  mapAuth_agree

theorem ptsto_agree_elim {σ : RAMap Loc (Ex V)} {l : Loc} {v : V} {P : HPred M}
    (h : σ.lookup l = some (Ex.ex v) → (mapAuth γheap σ ∗ ptsto l v) ⊢ P) :
    (mapAuth γheap σ ∗ ptsto l v) ⊢ P :=
  fun k hk => h (ptsto_agree k hk) k hk

theorem heap_upd {σ : RAMap Loc (Ex V)} {l : Loc} {v w : V} :
    ((mapAuth γheap σ : HPred M) ∗ ptsto l v) ⊢
      |==> (mapAuth γheap (σ.insert l (Ex.ex w)) ∗ ptsto l w) :=
  mapAuth_upd

theorem heap_alloc {σ : RAMap Loc (Ex V)} {l : Loc} {v : V} (hl : σ.lookup l = none) :
    (mapAuth γheap σ : HPred M) ⊢
      |==> (mapAuth γheap (σ.insert l (Ex.ex v)) ∗ ptsto l v) :=
  mapAuth_alloc_at hl trivial

theorem ownHeap_split {g1 g2 : AuthMap Loc (Ex V)} :
    (ownHeap (g1 ⬝ g2) : HPred M) ⊢ (ownHeap g1 ∗ ownHeap g2) :=
  entails_of_eq own_op

attribute [irreducible] ptsto

end Indirection

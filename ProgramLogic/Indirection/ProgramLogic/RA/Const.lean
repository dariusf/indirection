module

import Indirection.Base.RA
public import Indirection.ProgramLogic.RA.Option

@[expose] public section

namespace Indirection

universe u

/-! ## Constant RA functor, for resources which don't contain predicates -/

def ConstRA (α : Type u) : Type u → Type u := fun _ => α

instance {α : Type u} [RA α] {P : Type u} : RA (ConstRA α P) :=
  inferInstanceAs (RA α)

instance instConstRAFunctor {α : Type} [RA α] : RAFunctor (ConstRA α) where
  map _ a := a
  map_id := rfl
  map_comp _ _ := rfl
  map_op _ _ _ := rfl
  map_pcore _ a := by
    show RA.pcore a = (RA.pcore a).map (fun x => x)
    cases RA.pcore a <;> rfl
  map_valid _ _ h := h
  map_split _ a x y hx _ := ⟨x, y, hx, rfl, rfl⟩

end Indirection

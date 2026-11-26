module

public import Indirection.ProgramLogic.RA.Map
public import Indirection.ProgramLogic.Logic.Sep

public section

/-! # The ghost-heap world -/

abbrev Loc := Nat

open Indirection in
abbrev GHeap (M : Type → Type) [∀ P, RA (M P)] [RAFunctor M] : Type → Type :=
  RAMapF Loc M

namespace Indirection

variable (M : Type → Type) [∀ P, RA (M P)] [RAFunctor M]

abbrev RawPredAt (n : ℕ) : Type := Generic.RawPredAt (GHeap M) n

abbrev RawKnot : Type := Generic.RawKnot (GHeap M)

abbrev Knot : Type := Generic.Knot (GHeap M)

abbrev HPred : Type := Generic.HPred (GHeap M)

namespace Knot
export Generic.Knot (mk' mk'_level mk'_resource)
end Knot

end Indirection

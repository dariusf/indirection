module

public import Indirection.Base.RA

public section

namespace Indirection

universe u

/-- A local update. If `y` is part of a valid `x` with some remainder `mz`,
replacing `y` by `y'` turns `x` into a valid `x'` with the same remainder.
Iris' `(x, y) ~l~> (x', y')`. -/
@[expose] def LocalUpdate {α : Type u} [RA α] (x y x' y' : α) : Prop :=
  ∀ mz : Option α, RA.valid x → x = RA.opM y mz → RA.valid x' ∧ x' = RA.opM y' mz

theorem LocalUpdate.exclusive {α : Type u} [RA α] {x y x' : α}
    (hex : ∀ c, ¬ RA.valid (y ⬝ c))
    (hv : RA.valid x') :
    LocalUpdate x y x' x' := by
  intro mz hvx hd
  cases mz with
  | none => exact ⟨hv, rfl⟩
  | some c =>
    subst hd
    exact absurd hvx (hex c)

end Indirection

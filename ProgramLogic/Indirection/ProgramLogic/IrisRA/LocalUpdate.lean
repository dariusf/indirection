module

public import Indirection.Theory.IrisBase.CMRA

public section

namespace Indirection.Iris

universe u

@[expose] def LocalUpdate {α : Type u} [CMRA α] (x y x2 y2 : α) : Prop :=
  ∀ n (mz : Option α), ✓{n} x → x ≡{n}≡ CMRA.opM y mz → ✓{n} x2 ∧ x2 ≡{n}≡ CMRA.opM y2 mz

theorem LocalUpdate.exclusive {α : Type u} [CMRA α] {x y x2 : α}
    (hex : ∀ n c, ¬ ✓{n} (y ⬝ c))
    (hv : CMRA.valid x2) :
    LocalUpdate x y x2 x2 := by
  intro n mz hvx hd
  cases mz with
  | none => exact ⟨CMRA.valid_iff_validN.mp hv n, dist_refl n x2⟩
  | some c =>
    have hvy := CMRA.validN_ne hd hvx
    exact absurd hvy (hex n c)

end Indirection.Iris

module

public import Indirection.Base.RA

public section

namespace Indirection

instance instNatURA : URA Nat where
  op a b := a + b
  valid _ := True
  pcore _ := some 0
  op_comm := Nat.add_comm
  op_assoc := Nat.add_assoc
  valid_op_left _ _ _ := trivial
  pcore_op a c hc := by
    obtain rfl := Option.some.inj hc
    exact Nat.zero_add a
  pcore_idem a c hc := by
    obtain rfl := Option.some.inj hc
    rfl
  pcore_mono a c ca hc := by
    obtain rfl := Option.some.inj hc
    exact ⟨0, rfl, rfl⟩
  unit := 0
  unit_op_left := Nat.zero_add
  unit_valid := trivial
  unit_pcore := rfl

end Indirection

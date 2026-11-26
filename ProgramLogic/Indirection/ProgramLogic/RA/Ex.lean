module

public import Indirection.ProgramLogic.RA.Option

@[expose] public section

namespace Indirection

universe u

/-! ## Exclusive -/

inductive Ex (α : Type u) where
  | ex : α → Ex α
  | bad : Ex α

namespace Ex
variable {α : Type u}

def op : Ex α → Ex α → Ex α := fun _ _ => .bad

def valid : Ex α → Prop
  | .ex _ => True
  | .bad => False

end Ex

instance {α : Type u} : RA (Ex α) where
  op := Ex.op
  valid := Ex.valid
  pcore _ := none
  op_comm a b := rfl
  op_assoc a b c := rfl
  valid_op_left a b h := by
    cases a with
    | ex a => trivial
    | bad => exact absurd h (by simp [Ex.op, Ex.valid])
  pcore_op a c hc := by simp at hc
  pcore_idem a c hc := by simp at hc
  pcore_mono a c ca hc := by simp at hc

namespace Ex

@[simp] theorem op_bad {α : Type u} (a b : Ex α) : (a ⬝ b) = Ex.bad := rfl

theorem op_ex_valid_none {β : Type u} {v : β} {y : Option (Ex β)}
    (h : RA.valid ((some (Ex.ex v)) ⬝ y)) : y = none := by
  cases y with
  | none => rfl
  | some z => rw [OptionRA.op_some_some] at h; exact (h : False).elim

end Ex

end Indirection

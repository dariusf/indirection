module

public import Indirection.ProgramLogic.IrisRA.Option

@[expose] public section

namespace Indirection.Iris

universe u

inductive Ex (α : Type u) where
  | ex : α → Ex α
  | bad : Ex α

namespace Ex
variable {α : Type u}

def dist [OFE α] (n : Nat) : Ex α → Ex α → Prop
  | .ex a, .ex b => a ≡{n}≡ b
  | .bad, .bad => True
  | _, _ => False

def op : Ex α → Ex α → Ex α := fun _ _ => .bad

def valid : Ex α → Prop
  | .ex _ => True
  | .bad => False

end Ex

instance {α : Type u} [OFE α] : OFE (Ex α) where
  dist := Ex.dist
  dist_refl n a := by
    cases a with
    | ex a => exact dist_refl n a
    | bad => trivial
  dist_symm {n a b} h := by
    cases a <;> cases b
    · exact OFE.dist_symm h
    · exact h.elim
    · exact h.elim
    · trivial
  dist_trans {n a b c} h1 h2 := by
    cases a <;> cases b <;> cases c <;> try contradiction
    · exact OFE.dist_trans h1 h2
    · trivial
  dist_mono {n m a b} hm h := by
    cases a <;> cases b
    · exact OFE.dist_mono hm h
    · exact h.elim
    · exact h.elim
    · trivial
  eq_of_dist {a b} h := by
    cases a <;> cases b
    · exact congrArg Ex.ex (OFE.eq_of_dist h)
    · exact (h 0).elim
    · exact (h 0).elim
    · rfl

instance {α : Type u} [OFE α] : CMRA (Ex α) where
  op := Ex.op
  validN _ := Ex.valid
  valid := Ex.valid
  pcore _ := none
  op_ne _ _ _ _ := trivial
  pcore_ne _ hc := by simp at hc
  validN_ne {n a b} h hv := by
    cases a <;> cases b
    · trivial
    · exact h.elim
    · trivial
    · exact hv
  valid_iff_validN := ⟨fun h _ => h, fun h => h 0⟩
  validN_mono _ h := h
  op_comm a b := rfl
  op_assoc a b c := rfl
  validN_op_left {n a b} h := by
    cases a with
    | ex a => trivial
    | bad => exact absurd h (by simp [Ex.op, Ex.valid])
  pcore_op hc := by simp at hc
  pcore_idem hc := by simp at hc
  pcore_mono c hc := by simp at hc
  extend {n a b1 b2} hv h := by
    cases a with
    | ex a => exact h.elim
    | bad => exact hv.elim

namespace Ex

@[simp] theorem op_bad {α : Type u} [OFE α] (a b : Ex α) : (a ⬝ b) = Ex.bad := rfl

theorem op_ex_valid_none {β : Type u} [OFE β] {n : Nat} {v : β} {y : Option (Ex β)}
    (h : ✓{n} ((some (Ex.ex v)) ⬝ y)) : y = none := by
  cases y with
  | none => rfl
  | some z => rw [OptionCMRA.op_some_some] at h; exact (h : False).elim

end Ex

end Indirection.Iris

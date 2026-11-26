module

public import Indirection.ProgramLogic.Logic.Mask

public section

namespace Indirection

/-! ## The disjoint mask RA -/

inductive DisjMask where
  | mask : Mask → DisjMask
  | bad

namespace DisjMask

def op : DisjMask → DisjMask → DisjMask
  | .mask E1, .mask E2 =>
    if Mask.Disj E1 E2 then .mask (E1 ∪ E2) else .bad
  | _, _ => .bad

def valid : DisjMask → Prop
  | .mask _ => True
  | .bad => False

theorem op_comm (a b : DisjMask) : op a b = op b a := by
  cases a with
  | bad => cases b <;> rfl
  | mask E1 =>
    cases b with
    | bad => rfl
    | mask E2 =>
      by_cases h : Mask.Disj E1 E2
      · simp only [op, ite_eq_left h, ite_eq_left h.symm, Mask.union_comm]
      · simp only [op, ite_eq_right h, ite_eq_right (fun hs : Mask.Disj E2 E1 => h hs.symm)]

theorem op_assoc (a b c : DisjMask) : op (op a b) c = op a (op b c) := by
  cases a with
  | bad => cases b <;> cases c <;> rfl
  | mask E1 =>
  cases b with
  | bad => cases c <;> rfl
  | mask E2 =>
  cases c with
  | bad => by_cases h : Mask.Disj E1 E2 <;> simp only [op, h, reduceIte]
  | mask E3 =>
    by_cases h12 : Mask.Disj E1 E2 <;> by_cases h13 : Mask.Disj E1 E3 <;>
      by_cases h23 : Mask.Disj E2 E3
    · have hl : Mask.Disj (E1 ∪ E2) E3 := Mask.disj_union_left.mpr ⟨h13, h23⟩
      have hr : Mask.Disj E1 (E2 ∪ E3) := Mask.disj_union_right.mpr ⟨h12, h13⟩
      simp only [op, ite_eq_left h12, ite_eq_left h23, ite_eq_left hl, ite_eq_left hr, Mask.union_assoc]
    · simp only [op, ite_eq_left h12, ite_eq_right h23,
        ite_eq_right (fun h => h23 (Mask.disj_union_left.mp h).2)]
    · simp only [op, ite_eq_left h12, ite_eq_left h23,
        ite_eq_right (fun h => h13 (Mask.disj_union_left.mp h).1),
        ite_eq_right (fun h => h13 (Mask.disj_union_right.mp h).2)]
    · simp only [op, ite_eq_left h12, ite_eq_right h23,
        ite_eq_right (fun h => h13 (Mask.disj_union_left.mp h).1)]
    · simp only [op, ite_eq_right h12, ite_eq_left h23,
        ite_eq_right (fun h => h12 (Mask.disj_union_right.mp h).1)]
    · simp only [op, ite_eq_right h12, ite_eq_right h23]
    · simp only [op, ite_eq_right h12, ite_eq_left h23,
        ite_eq_right (fun h => h12 (Mask.disj_union_right.mp h).1)]
    · simp only [op, ite_eq_right h12, ite_eq_right h23]

end DisjMask

instance instDisjMaskRA : RA DisjMask where
  op := DisjMask.op
  valid := DisjMask.valid
  pcore _ := none
  op_comm := DisjMask.op_comm
  op_assoc := DisjMask.op_assoc
  valid_op_left a b h := by
    cases a with
    | mask E => trivial
    | bad => exact absurd h (by simp [DisjMask.op, DisjMask.valid])
  pcore_op a c hc := by simp at hc
  pcore_idem a c hc := by simp at hc
  pcore_mono a c ca hc := by simp at hc

namespace DisjMask

@[simp] theorem valid_mask (E : Mask) : RA.valid (DisjMask.mask E) := trivial

@[simp] theorem not_valid_bad : ¬ RA.valid DisjMask.bad := id

theorem op_mask_disj {E1 E2 : Mask} (h : Mask.Disj E1 E2) :
    (DisjMask.mask E1 ⬝ DisjMask.mask E2) = DisjMask.mask (E1 ∪ E2) := by
  show DisjMask.op _ _ = _; simp only [DisjMask.op, ite_eq_left h]

theorem valid_op_iff {E1 E2 : Mask} :
    RA.valid (DisjMask.mask E1 ⬝ DisjMask.mask E2) ↔ Mask.Disj E1 E2 := by
  constructor
  · intro h
    by_contra hc
    revert h
    show ¬ RA.valid (DisjMask.op _ _); simp only [DisjMask.op, ite_eq_right hc]; exact id
  · intro h; rw [op_mask_disj h]; exact valid_mask _

end DisjMask

end Indirection

module

public import Indirection.Base.RA

public section

namespace Indirection

universe u

/-! ## Option β

Makes any RA unital. -/

namespace OptionRA
variable {β : Type u} [RA β]

@[expose] def op : Option β → Option β → Option β
  | none, y => y
  | x, none => x
  | some a, some b => some (a ⬝ b)

@[expose] def valid : Option β → Prop
  | none => True
  | some b => RA.valid b

@[expose] def pcore : Option β → Option (Option β)
  | none => some none
  | some b => some (RA.pcore b)

end OptionRA

instance instOptionRA {β : Type u} [RA β] : RA (Option β) where
  op := OptionRA.op
  valid := OptionRA.valid
  pcore := OptionRA.pcore
  op_comm a b := by cases a <;> cases b <;> simp [OptionRA.op, RA.op_comm]
  op_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [OptionRA.op, RA.op_assoc]
  valid_op_left a b h := by
    cases a with
    | none => trivial
    | some a =>
      cases b with
      | none => exact h
      | some b => exact RA.valid_op_left a b h
  pcore_op a c hc := by
    cases a with
    | none => cases hc; rfl
    | some a =>
      simp only [OptionRA.pcore, Option.some.injEq] at hc
      subst hc
      cases hp : RA.pcore a with
      | none => rfl
      | some w =>
        show OptionRA.op (some w) (some a) = some a
        simp only [OptionRA.op]
        exact congrArg some (RA.pcore_op a w hp)
  pcore_idem a c hc := by
    cases a with
    | none => cases hc; rfl
    | some a =>
      simp only [OptionRA.pcore, Option.some.injEq] at hc
      subst hc
      cases hp : RA.pcore a with
      | none => rfl
      | some w =>
        show OptionRA.pcore (some w) = some (some w)
        rw [OptionRA.pcore, RA.pcore_idem a w hp]
  pcore_mono a c ca hc := by
    cases a with
    | none =>
      obtain rfl : ca = none := (Option.some.inj hc).symm
      refine ⟨OptionRA.pcore c |>.getD none, ?_, rfl⟩
      cases c <;> rfl
    | some a =>
      simp only [OptionRA.pcore] at hc
      obtain rfl : ca = RA.pcore a := (Option.some.inj hc).symm
      cases c with
      | none =>
        refine ⟨RA.pcore a, rfl, ?_⟩
        cases hp : RA.pcore a with
        | none => rfl
        | some w =>
          show some (w ⬝ w) = some w
          rw [RA.pcore_op w w (RA.pcore_idem a w hp)]
      | some c =>
        refine ⟨RA.pcore (a ⬝ c), rfl, ?_⟩
        cases hp : RA.pcore a with
        | none => rfl
        | some ia =>
          obtain ⟨icb, hicb, habs⟩ := RA.pcore_mono a c ia hp
          rw [hicb]
          show some (ia ⬝ icb) = some icb
          rw [habs]

namespace OptionRA

@[simp] theorem op_none_left {β : Type u} [RA β] (x : Option β) :
    (none : Option β) ⬝ x = x := rfl

@[simp] theorem op_none_right {β : Type u} [RA β] (x : Option β) :
    x ⬝ (none : Option β) = x := by cases x <;> rfl

theorem op_some_some {β : Type u} [RA β] (a b : β) :
    (some a) ⬝ (some b) = some (a ⬝ b) := rfl

theorem op_eq_none {β : Type u} [RA β] {x y : Option β} :
    x ⬝ y = none ↔ x = none ∧ y = none := by
  cases x <;> cases y <;>
    simp [op_none_left, op_none_right, op_some_some]

end OptionRA

theorem OptionRA.pcore_eq {β : Type u} [RA β] (x : Option β) :
    RA.pcore x = some (x.bind RA.pcore) := by
  cases x <;> rfl

theorem OptionRA.incl_refl {β : Type u} [RA β] (a : Option β) : a ≼ a :=
  ⟨none, (OptionRA.op_none_right a).symm⟩

abbrev RA.inclEq {β : Type u} [RA β] (a b : β) : Prop := (some a : Option β) ≼ some b

theorem RA.inclEq_iff {β : Type u} [RA β] {a b : β} :
    RA.inclEq a b ↔ b = a ∨ a ≼ b := by
  constructor
  · rintro ⟨o, ho⟩
    cases o with
    | none =>
      rw [OptionRA.op_none_right] at ho
      exact Or.inl (Option.some.inj ho)
    | some d => exact Or.inr ⟨d, Option.some.inj ho⟩
  · rintro (rfl | ⟨d, rfl⟩)
    · exact OptionRA.incl_refl _
    · exact ⟨some d, rfl⟩

theorem RA.incl_of_inclEq_of_pcore_eq {β : Type u} [RA β] {a b : β}
    (h : RA.inclEq a b)
    (hp : RA.pcore a = some a) :
    a ≼ b := by
  rcases RA.inclEq_iff.mp h with rfl | h
  · exact RA.incl_of_absorb (RA.pcore_op _ _ hp)
  · exact h

end Indirection

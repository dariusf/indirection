module

public import Indirection.Theory.IrisBase.CMRA

public section

namespace Indirection.Iris

universe u

namespace OptionOFE
variable {β : Type u} [OFE β]

@[expose] def dist (n : Nat) : Option β → Option β → Prop
  | none, none => True
  | some a, some b => a ≡{n}≡ b
  | _, _ => False

end OptionOFE

instance instOptionOFE {β : Type u} [OFE β] : OFE (Option β) where
  dist := OptionOFE.dist
  dist_refl n a := by
    cases a with
    | none => trivial
    | some a => exact dist_refl n a
  dist_symm {n a b} h := by
    cases a <;> cases b
    · trivial
    · exact h.elim
    · exact h.elim
    · exact OFE.dist_symm h
  dist_trans {n a b c} h1 h2 := by
    cases a <;> cases b <;> cases c <;> try contradiction
    · trivial
    · exact OFE.dist_trans h1 h2
  dist_mono {n m a b} hm h := by
    cases a <;> cases b
    · trivial
    · exact h.elim
    · exact h.elim
    · exact OFE.dist_mono hm h
  eq_of_dist {a b} h := by
    cases a <;> cases b
    · rfl
    · exact (h 0).elim
    · exact (h 0).elim
    · exact congrArg some (OFE.eq_of_dist h)

namespace OptionCMRA
variable {β : Type u} [CMRA β]

@[expose] def op : Option β → Option β → Option β
  | none, y => y
  | x, none => x
  | some a, some b => some (a ⬝ b)

@[expose] def validN (n : Nat) : Option β → Prop
  | none => True
  | some b => ✓{n} b

@[expose] def valid : Option β → Prop
  | none => True
  | some b => CMRA.valid b

@[expose] def pcore : Option β → Option (Option β)
  | none => some none
  | some b => some (CMRA.pcore b)

end OptionCMRA

instance instOptionCMRA {β : Type u} [CMRA β] : CMRA (Option β) where
  op := OptionCMRA.op
  validN := OptionCMRA.validN
  valid := OptionCMRA.valid
  pcore := OptionCMRA.pcore
  op_ne {n} a b1 b2 h := by
    cases a with
    | none => exact h
    | some a =>
      cases b1 <;> cases b2
      · exact dist_refl n a
      · exact h.elim
      · exact h.elim
      · exact CMRA.op_ne a h
  pcore_ne {n a b c} h hc := by
    cases a <;> cases b
    · exact ⟨c, hc, dist_refl n c⟩
    · exact h.elim
    · exact h.elim
    · rename_i a b
      simp only [OptionCMRA.pcore, Option.some.injEq] at hc
      subst hc
      exists CMRA.pcore b, rfl
      cases hp : CMRA.pcore a with
      | none =>
        cases hq : CMRA.pcore b with
        | none => trivial
        | some w =>
          obtain ⟨v, hv, _⟩ := CMRA.pcore_ne (dist_symm h) hq
          rw [hp] at hv
          contradiction
      | some w =>
        obtain ⟨v, hv, hd⟩ := CMRA.pcore_ne h hp
        rw [hv]
        exact hd
  validN_ne {n a b} h hv := by
    cases a <;> cases b
    · trivial
    · exact h.elim
    · exact h.elim
    · exact CMRA.validN_ne h hv
  valid_iff_validN {a} := by
    cases a with
    | none => exact ⟨fun _ _ => trivial, fun _ => trivial⟩
    | some a => exact CMRA.valid_iff_validN
  validN_mono {n m a} hm h := by
    cases a with
    | none => trivial
    | some a => exact CMRA.validN_mono hm h
  op_comm a b := by cases a <;> cases b <;> simp [OptionCMRA.op, CMRA.op_comm]
  op_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [OptionCMRA.op, CMRA.op_assoc]
  validN_op_left {n a b} h := by
    cases a with
    | none => trivial
    | some a =>
      cases b with
      | none => exact h
      | some b => exact CMRA.validN_op_left h
  pcore_op {a c} hc := by
    cases a with
    | none => cases hc; rfl
    | some a =>
      simp only [OptionCMRA.pcore, Option.some.injEq] at hc
      subst hc
      cases hp : CMRA.pcore a with
      | none => rfl
      | some w =>
        show OptionCMRA.op (some w) (some a) = some a
        simp only [OptionCMRA.op]
        exact congrArg some (CMRA.pcore_op hp)
  pcore_idem {a c} hc := by
    cases a with
    | none => cases hc; rfl
    | some a =>
      simp only [OptionCMRA.pcore, Option.some.injEq] at hc
      subst hc
      cases hp : CMRA.pcore a with
      | none => rfl
      | some w =>
        show OptionCMRA.pcore (some w) = some (some w)
        rw [OptionCMRA.pcore, CMRA.pcore_idem hp]
  pcore_mono {a ca} c hc := by
    cases a with
    | none =>
      obtain rfl : ca = none := (Option.some.inj hc).symm
      exists OptionCMRA.pcore c |>.getD none
      cases c <;> rfl
    | some a =>
      simp only [OptionCMRA.pcore] at hc
      obtain rfl : ca = CMRA.pcore a := (Option.some.inj hc).symm
      cases c with
      | none =>
        exists none
        cases hp : CMRA.pcore a <;> exact congrArg some hp
      | some c =>
        cases hp : CMRA.pcore a with
        | none => exact ⟨CMRA.pcore (a ⬝ c), rfl⟩
        | some ia =>
          obtain ⟨icb, hicb⟩ := CMRA.pcore_mono c hp
          exists some icb
          exact congrArg some hicb
  extend {n a b1 b2} hv h := by
    cases a with
    | none =>
      cases b1 <;> cases b2
      · exact ⟨none, none, rfl, trivial, trivial⟩
      · exact h.elim
      · exact h.elim
      · exact h.elim
    | some a =>
      cases b1 <;> cases b2
      · exact h.elim
      · exact ⟨none, some a, rfl, trivial, h⟩
      · exact ⟨some a, none, rfl, h, trivial⟩
      · obtain ⟨a1, a2, ha, h1, h2⟩ := CMRA.extend hv h
        exact ⟨some a1, some a2, congrArg some ha, h1, h2⟩

namespace OptionCMRA

@[simp] theorem op_none_left {β : Type u} [CMRA β] (x : Option β) :
    (none : Option β) ⬝ x = x := rfl

@[simp] theorem op_none_right {β : Type u} [CMRA β] (x : Option β) :
    x ⬝ (none : Option β) = x := by cases x <;> rfl

theorem op_some_some {β : Type u} [CMRA β] (a b : β) :
    (some a) ⬝ (some b) = some (a ⬝ b) := rfl

theorem op_eq_none {β : Type u} [CMRA β] {x y : Option β} :
    x ⬝ y = none ↔ x = none ∧ y = none := by
  cases x <;> cases y <;>
    simp [op_none_left, op_none_right, op_some_some]

end OptionCMRA

theorem OptionCMRA.pcore_eq {β : Type u} [CMRA β] (x : Option β) :
    CMRA.pcore x = some (x.bind CMRA.pcore) := by
  cases x <;> rfl

theorem OptionCMRA.incl_refl {β : Type u} [CMRA β] (a : Option β) : a ≼ a :=
  ⟨none, (OptionCMRA.op_none_right a).symm⟩

abbrev CMRA.inclEq {β : Type u} [CMRA β] (a b : β) : Prop := (some a : Option β) ≼ some b

theorem CMRA.inclEq_iff {β : Type u} [CMRA β] {a b : β} :
    CMRA.inclEq a b ↔ b = a ∨ a ≼ b := by
  constructor
  · rintro ⟨o, ho⟩
    cases o with
    | none =>
      rw [OptionCMRA.op_none_right] at ho
      exact Or.inl (Option.some.inj ho)
    | some d => exact Or.inr ⟨d, Option.some.inj ho⟩
  · rintro (rfl | ⟨d, rfl⟩)
    · exact OptionCMRA.incl_refl _
    · exact ⟨some d, rfl⟩

theorem CMRA.incl_of_inclEq_of_pcore_eq {β : Type u} [CMRA β] {a b : β}
    (h : CMRA.inclEq a b)
    (hp : CMRA.pcore a = some a) :
    a ≼ b := by
  rcases CMRA.inclEq_iff.mp h with rfl | h
  · exact ⟨_, (CMRA.pcore_op hp).symm⟩
  · exact h

end Indirection.Iris

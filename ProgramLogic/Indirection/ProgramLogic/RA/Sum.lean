module

public import Indirection.Base.RA

@[expose] public section

namespace Indirection


/-! ## Sums

Iris: `csum` -/

inductive RASum (α β : Type) where
  | inl (a : α)
  | inr (b : β)
  | bot

abbrev RASumF (M1 M2 : Type → Type) : Type → Type := fun P => RASum (M1 P) (M2 P)

namespace RASum
variable {α β : Type} [RA α] [RA β]

/-- `inl ⬝ inr = bot` -/
def op : RASum α β → RASum α β → RASum α β
  | inl a, inl b => inl (a ⬝ b)
  | inl _, inr _ => bot
  | inl _, bot => bot
  | inr _, inl _ => bot
  | inr a, inr b => inr (a ⬝ b)
  | inr _, bot => bot
  | bot, _ => bot

def valid : RASum α β → Prop
  | inl a => RA.valid a
  | inr b => RA.valid b
  | bot => False

def pcore : RASum α β → Option (RASum α β)
  | inl a => (RA.pcore a).map inl
  | inr b => (RA.pcore b).map inr
  | bot => some bot

end RASum

instance instRASumRA {α β : Type} [RA α] [RA β] : RA (RASum α β) where
  op := RASum.op
  valid := RASum.valid
  pcore := RASum.pcore
  op_comm a b := by
    cases a <;> cases b <;> simp only [RASum.op] <;> rw [RA.op_comm]
  op_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp only [RASum.op] <;> rw [RA.op_assoc]
  valid_op_left a b h := by
    cases a with
    | inl a =>
      cases b with
      | inl b => exact RA.valid_op_left a b h
      | inr b => exact h.elim
      | bot => exact h.elim
    | inr a =>
      cases b with
      | inl b => exact h.elim
      | inr b => exact RA.valid_op_left a b h
      | bot => exact h.elim
    | bot => exact h.elim
  pcore_op a c hc := by
    cases a with
    | inl a =>
      cases hp : RA.pcore a with
      | none => simp only [RASum.pcore, hp] at hc; simp at hc
      | some w =>
        simp only [RASum.pcore, hp] at hc
        simp only [Option.map_some, Option.some.injEq] at hc
        subst hc
        show RASum.inl (w ⬝ a) = RASum.inl a
        rw [RA.pcore_op a w hp]
    | inr b =>
      cases hp : RA.pcore b with
      | none => simp only [RASum.pcore, hp] at hc; simp at hc
      | some w =>
        simp only [RASum.pcore, hp] at hc
        simp only [Option.map_some, Option.some.injEq] at hc
        subst hc
        show RASum.inr (w ⬝ b) = RASum.inr b
        rw [RA.pcore_op b w hp]
    | bot =>
      obtain rfl : c = RASum.bot := (Option.some.inj hc).symm
      rfl
  pcore_idem a c hc := by
    cases a with
    | inl a =>
      cases hp : RA.pcore a with
      | none => simp only [RASum.pcore, hp] at hc; simp at hc
      | some w =>
        simp only [RASum.pcore, hp] at hc
        simp only [Option.map_some, Option.some.injEq] at hc
        subst hc
        show (RA.pcore w).map RASum.inl = some (RASum.inl w)
        rw [RA.pcore_idem a w hp]; rfl
    | inr b =>
      cases hp : RA.pcore b with
      | none => simp only [RASum.pcore, hp] at hc; simp at hc
      | some w =>
        simp only [RASum.pcore, hp] at hc
        simp only [Option.map_some, Option.some.injEq] at hc
        subst hc
        show (RA.pcore w).map RASum.inr = some (RASum.inr w)
        rw [RA.pcore_idem b w hp]; rfl
    | bot =>
      obtain rfl : c = RASum.bot := (Option.some.inj hc).symm
      rfl
  pcore_mono a c ca hc := by
    cases a with
    | inl a =>
      cases hp : RA.pcore a with
      | none => simp only [RASum.pcore, hp] at hc; simp at hc
      | some w =>
        simp only [RASum.pcore, hp] at hc
        simp only [Option.map_some, Option.some.injEq] at hc
        subst hc
        cases c with
        | inl c =>
          obtain ⟨cb, hcb, habs⟩ := RA.pcore_mono a c w hp
          refine ⟨RASum.inl cb, ?_, ?_⟩
          · show (RA.pcore (a ⬝ c)).map RASum.inl = some (RASum.inl cb)
            rw [hcb]; rfl
          · show RASum.inl (w ⬝ cb) = RASum.inl cb
            rw [habs]
        | inr c => exact ⟨RASum.bot, rfl, rfl⟩
        | bot => exact ⟨RASum.bot, rfl, rfl⟩
    | inr b =>
      cases hp : RA.pcore b with
      | none => simp only [RASum.pcore, hp] at hc; simp at hc
      | some w =>
        simp only [RASum.pcore, hp] at hc
        simp only [Option.map_some, Option.some.injEq] at hc
        subst hc
        cases c with
        | inl c => exact ⟨RASum.bot, rfl, rfl⟩
        | inr c =>
          obtain ⟨cb, hcb, habs⟩ := RA.pcore_mono b c w hp
          refine ⟨RASum.inr cb, ?_, ?_⟩
          · show (RA.pcore (b ⬝ c)).map RASum.inr = some (RASum.inr cb)
            rw [hcb]; rfl
          · show RASum.inr (w ⬝ cb) = RASum.inr cb
            rw [habs]
        | bot => exact ⟨RASum.bot, rfl, rfl⟩
    | bot =>
      obtain rfl : ca = RASum.bot := (Option.some.inj hc).symm
      exact ⟨RASum.bot, rfl, rfl⟩

namespace RASum
variable {α β : Type} [RA α] [RA β]

@[simp] theorem op_inl_inl (a b : α) :
    (inl a : RASum α β) ⬝ inl b = inl (a ⬝ b) := rfl

@[simp] theorem op_inr_inr (a b : β) :
    (inr a : RASum α β) ⬝ inr b = inr (a ⬝ b) := rfl

@[simp] theorem op_inl_inr (a : α) (b : β) :
    (inl a : RASum α β) ⬝ inr b = bot := rfl

@[simp] theorem op_inl_bot (a : α) :
    (inl a : RASum α β) ⬝ bot = bot := rfl

@[simp] theorem op_inr_inl (a : β) (b : α) :
    (inr a : RASum α β) ⬝ inl b = bot := rfl

@[simp] theorem op_inr_bot (a : β) :
    (inr a : RASum α β) ⬝ bot = bot := rfl

@[simp] theorem op_bot (x : RASum α β) : (bot : RASum α β) ⬝ x = bot := by
  cases x <;> rfl

@[simp] theorem valid_inl (a : α) : RA.valid (inl a : RASum α β) ↔ RA.valid a := Iff.rfl

@[simp] theorem valid_inr (b : β) : RA.valid (inr b : RASum α β) ↔ RA.valid b := Iff.rfl

@[simp] theorem not_valid_bot : ¬ RA.valid (bot : RASum α β) := id

end RASum

namespace RASumF
variable {M1 M2 : Type → Type} [∀ P, RA (M1 P)] [∀ P, RA (M2 P)] [RAFunctor M1] [RAFunctor M2]

def map {P Q : Type} (f : P → Q) : RASumF M1 M2 P → RASumF M1 M2 Q
  | .inl a => .inl (RAFunctor.map f a)
  | .inr b => .inr (RAFunctor.map f b)
  | .bot => .bot

@[simp] theorem map_inl {P Q : Type} (f : P → Q) (a : M1 P) :
    map (M1 := M1) (M2 := M2) f (.inl a) = .inl (RAFunctor.map f a) := rfl

@[simp] theorem map_inr {P Q : Type} (f : P → Q) (b : M2 P) :
    map (M1 := M1) (M2 := M2) f (.inr b) = .inr (RAFunctor.map f b) := rfl

@[simp] theorem map_bot {P Q : Type} (f : P → Q) :
    map (M1 := M1) (M2 := M2) f (P := P) .bot = .bot := rfl

end RASumF

instance instRASumFRAFunctor {M1 M2 : Type → Type} [∀ P, RA (M1 P)] [∀ P, RA (M2 P)]
    [RAFunctor M1] [RAFunctor M2] : RAFunctor (RASumF M1 M2) where
  map := RASumF.map
  map_id := by
    intro P
    funext a
    cases a <;> simp only [RASumF.map, RAFunctor.map_id, id]
  map_comp f g := by
    funext a
    cases a <;> simp only [RASumF.map, RAFunctor.map_comp, Function.comp_apply]
  map_op f a b := by
    cases a <;> cases b <;> simp only [RASum.op_inl_inl, RASum.op_inr_inr, RASum.op_inl_inr,
      RASum.op_inl_bot, RASum.op_inr_inl, RASum.op_inr_bot, RASum.op_bot,
      RASumF.map_inl, RASumF.map_inr, RASumF.map_bot, RAFunctor.map_op]
  map_pcore f a := by
    cases a with
    | inl a =>
      show (RA.pcore (RAFunctor.map f a)).map RASum.inl
        = ((RA.pcore a).map RASum.inl).map (RASumF.map f)
      rw [RAFunctor.map_pcore, Option.map_map, Option.map_map]
      rfl
    | inr b =>
      show (RA.pcore (RAFunctor.map f b)).map RASum.inr
        = ((RA.pcore b).map RASum.inr).map (RASumF.map f)
      rw [RAFunctor.map_pcore, Option.map_map, Option.map_map]
      rfl
    | bot => rfl
  map_valid f a h := by
    cases a with
    | inl a => exact RAFunctor.map_valid f a h
    | inr b => exact RAFunctor.map_valid f b h
    | bot => exact h.elim
  map_split f a x y hxy hv := by
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        obtain ⟨a1, rfl⟩ : ∃ a1, a = RASum.inl a1 := by
          cases a with
          | inl a1 => exact ⟨a1, rfl⟩
          | inr b1 => exact absurd hxy (by simp)
          | bot => exact absurd hxy (by simp)
        have hm : RAFunctor.map f a1 = x ⬝ y := by simpa using hxy
        obtain ⟨x1, y1, rfl, hx1, hy1⟩ := RAFunctor.map_split f a1 x y hm hv
        exact ⟨RASum.inl x1, RASum.inl y1, rfl, by simp [hx1], by simp [hy1]⟩
      | inr y => exact hv.elim
      | bot => exact hv.elim
    | inr x =>
      cases y with
      | inl y => exact hv.elim
      | inr y =>
        obtain ⟨a1, rfl⟩ : ∃ a1, a = RASum.inr a1 := by
          cases a with
          | inl b1 => exact absurd hxy (by simp)
          | inr a1 => exact ⟨a1, rfl⟩
          | bot => exact absurd hxy (by simp)
        have hm : RAFunctor.map f a1 = x ⬝ y := by simpa using hxy
        obtain ⟨x1, y1, rfl, hx1, hy1⟩ := RAFunctor.map_split f a1 x y hm hv
        exact ⟨RASum.inr x1, RASum.inr y1, rfl, by simp [hx1], by simp [hy1]⟩
      | bot => exact hv.elim
    | bot => exact hv.elim

namespace RASumF
variable {M1 M2 : Type → Type} [∀ P, RA (M1 P)] [∀ P, RA (M2 P)] [RAFunctor M1] [RAFunctor M2]

@[simp] theorem rmap_inl {P Q : Type} (f : P → Q) (a : M1 P) :
    RAFunctor.map (M := RASumF M1 M2) f (.inl a) = .inl (RAFunctor.map f a) := rfl

@[simp] theorem rmap_inr {P Q : Type} (f : P → Q) (b : M2 P) :
    RAFunctor.map (M := RASumF M1 M2) f (.inr b) = .inr (RAFunctor.map f b) := rfl

@[simp] theorem rmap_bot {P Q : Type} (f : P → Q) :
    RAFunctor.map (M := RASumF M1 M2) f (P := P) .bot = .bot := rfl

end RASumF

theorem RASum.inl_update_inr {α β : Type} [RA α] [RA β] {a : α} {b : β}
    (hex : ∀ c, ¬ RA.valid (a ⬝ c))
    (hb : RA.valid b) :
    (RASum.inl a : RASum α β) ~~> (· = RASum.inr b) := by
  intro c hc
  cases c with
  | none => exact ⟨RASum.inr b, rfl, hb⟩
  | some d =>
    cases d with
    | inl d => exact absurd hc (hex d)
    | inr d => exact False.elim hc
    | bot => exact False.elim hc

end Indirection

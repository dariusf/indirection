module

@[expose] public section

namespace Indirection

universe u v

class RA (α : Type u) where
  op : α → α → α
  valid : α → Prop
  pcore : α → Option α
  op_comm : ∀ a b, op a b = op b a
  op_assoc : ∀ a b c, op (op a b) c = op a (op b c)
  valid_op_left : ∀ a b, valid (op a b) → valid a
  pcore_op : ∀ a c, pcore a = some c → op c a = a
  pcore_idem : ∀ a c, pcore a = some c → pcore c = some c
  pcore_mono : ∀ a c ca, pcore a = some ca →
    ∃ cb, pcore (op a c) = some cb ∧ op ca cb = cb

infixl:70 " ⬝ " => RA.op

/-- Iris' ucmra -/
class URA (α : Type u) extends RA α where
  unit : α
  unit_op_left : ∀ a, unit ⬝ a = a
  unit_valid : valid unit
  unit_pcore : pcore unit = some unit

def RA.opM {α : Type u} [RA α] (a : α) : Option α → α
  | none => a
  | some c => a ⬝ c

/-- Frame-preserving update. `a` may step to some element of `B` without
invalidating any frame `c`. -/
def fpUpdate {α : Type u} [RA α] (a : α) (B : α → Prop) : Prop :=
  ∀ c : Option α, RA.valid (RA.opM a c) →
    ∃ b, B b ∧ RA.valid (RA.opM b c)

infix:50 " ~~> " => fpUpdate

/-- Close to Iris' `rFunctor`, but covariant, has `map_split`, and works on RAs rather than CMRAs -/
class RAFunctor (M : Type u → Type v) [∀ P, RA (M P)] where
  map : {P Q : Type u} → (P → Q) → M P → M Q
  map_id : ∀ {P : Type u}, map (id : P → P) = id
  map_comp : ∀ {P Q R : Type u} (f : Q → R) (g : P → Q),
    map (f ∘ g) = map f ∘ map g
  map_op : ∀ {P Q : Type u} (f : P → Q) (a b : M P),
    map f (a ⬝ b) = map f a ⬝ map f b
  map_pcore : ∀ {P Q : Type u} (f : P → Q) (a : M P),
    RA.pcore (map f a) = (RA.pcore a).map (map f)
  map_valid : ∀ {P Q : Type u} (f : P → Q) (a : M P),
    RA.valid a → RA.valid (map f a)
  /-- VST/MSL's `age1_join_eq`, making this an ageable separation algebra -/
  map_split : ∀ {P Q : Type u} (f : P → Q) (a : M P) (b1 b2 : M Q),
    map f a = b1 ⬝ b2 → RA.valid (b1 ⬝ b2) →
    ∃ a1 a2, a = a1 ⬝ a2 ∧ map f a1 = b1 ∧ map f a2 = b2

namespace RA

theorem valid_op_right {α : Type u} [RA α] (a b : α) (h : valid (a ⬝ b)) : valid b :=
  valid_op_left b a (op_comm a b ▸ h)

def incl {α : Type u} [RA α] (a b : α) : Prop := ∃ c : α, b = a ⬝ c

infix:50 " ≼ " => incl

-- Inclusion is not reflexive in general, only for URAs

theorem incl_trans {α : Type u} [RA α] {a b c : α} (h1 : a ≼ b) (h2 : b ≼ c) : a ≼ c := by
  obtain ⟨c1, rfl⟩ := h1
  obtain ⟨c2, rfl⟩ := h2
  exact ⟨c1 ⬝ c2, op_assoc a c1 c2⟩

theorem valid_of_incl {α : Type u} [RA α] {a b : α} (hi : a ≼ b) (hv : valid b) : valid a := by
  obtain ⟨c, rfl⟩ := hi
  exact valid_op_left _ _ hv

/-- Core monotonicity for incl -/
theorem pcore_mono_incl {α : Type u} [RA α] {a b ca : α}
    (hi : a ≼ b)
    (hc : pcore a = some ca) :
    ∃ cb, pcore b = some cb ∧ ca ≼ cb := by
  obtain ⟨c, rfl⟩ := hi
  obtain ⟨cb, hcb, hop⟩ := pcore_mono a c ca hc
  exact ⟨cb, hcb, cb, hop.symm⟩

theorem incl_op_left {α : Type u} [RA α] {a b c : α} (hi : a ⬝ b ≼ c) : a ≼ c := by
  obtain ⟨d, rfl⟩ := hi
  exact ⟨b ⬝ d, op_assoc a b d⟩

theorem incl_of_absorb {α : Type u} [RA α] {a b : α}
  (h : a ⬝ b = b) : a ≼ b :=
  ⟨b, h.symm⟩

theorem absorb_of_incl {α : Type u} [RA α] {a b : α} (h_idem : a ⬝ a = a) (h_incl : a ≼ b) :
    a ⬝ b = b := by
  obtain ⟨c, rfl⟩ := h_incl
  rw [← op_assoc, h_idem]

theorem pcore_dup {α : Type u} [RA α] {a ca : α} (h : pcore a = some ca) : ca ⬝ ca = ca :=
  pcore_op ca ca (pcore_idem a ca h)

theorem pcore_mono_iff {α : Type u} [RA α] {a ca : α} (hc : pcore a = some ca) (cb : α) :
    ca ⬝ cb = cb ↔ ca ≼ cb :=
  ⟨incl_of_absorb, absorb_of_incl (pcore_dup hc)⟩

theorem incl_op {α : Type} [RA α] {a b x y : α} (ha : a ≼ x) (hb : b ≼ y) :
    a ⬝ b ≼ x ⬝ y := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  exists c ⬝ d
  calc (a ⬝ c) ⬝ (b ⬝ d) = a ⬝ (c ⬝ (b ⬝ d)) := op_assoc _ _ _
    _ = a ⬝ ((c ⬝ b) ⬝ d) := by rw [← op_assoc c b d]
    _ = a ⬝ ((b ⬝ c) ⬝ d) := by rw [op_comm b c]
    _ = a ⬝ (b ⬝ (c ⬝ d)) := by rw [op_assoc b c d]
    _ = (a ⬝ b) ⬝ (c ⬝ d) := (op_assoc _ _ _).symm

theorem valid_op_left_of_eq {α : Type u} [RA α] {a b c : α} (heq : c = a ⬝ b) (hv : valid c) :
  valid a := valid_op_left a b (heq ▸ hv)

theorem valid_op_right_of_eq {α : Type u} [RA α] {a b c : α} (heq : c = a ⬝ b) (hv : valid c) :
  valid b := valid_op_right a b (heq ▸ hv)

end RA

namespace URA
variable {α : Type u} [URA α]

theorem unit_op_right (a : α) : a ⬝ unit = a :=
  RA.op_comm (unit : α) a ▸ unit_op_left a

theorem incl_refl (a : α) : a ≼ a :=
  ⟨unit, (unit_op_right a).symm⟩

theorem unit_incl (a : α) : (unit : α) ≼ a :=
  ⟨a, (unit_op_left a).symm⟩

theorem pcore_total (a : α) : ∃ c, RA.pcore a = some c :=
  let ⟨c, hc, _⟩ := RA.pcore_mono_incl (unit_incl a) unit_pcore
  ⟨c, hc⟩

theorem pcore_eq_unit_of_op_eq_unit {a b : α}
    (h : a ⬝ b = unit) :
    RA.pcore a = some (unit : α) := by
  obtain ⟨c, hc⟩ := pcore_total a
  obtain ⟨cb, hcb, hcc⟩ := RA.pcore_mono a b c hc
  rw [h, unit_pcore] at hcb
  obtain rfl := Option.some.inj hcb
  rw [unit_op_right] at hcc
  exact hcc ▸ hc

def core (a : α) : α := (RA.pcore a).getD a

theorem core_spec (a : α) : RA.pcore a = some (core a) := by
  obtain ⟨c, h⟩ := pcore_total a
  simp only [core, h, Option.getD]

theorem core_op (c : α) :
    core c ⬝ c = c :=
  RA.pcore_op c (core c) (core_spec c)

theorem core_idem (c : α) :
    core (core c) = core c := by
  have h := core_spec (core c)
  rw [RA.pcore_idem c (core c) (core_spec c)] at h
  exact (Option.some.inj h).symm

theorem core_dup (c : α) :
    core c ⬝ core c = core c :=
  RA.pcore_op (core c) (core c) (RA.pcore_idem c (core c) (core_spec c))

theorem core_incl (c : α) :
    core c ≼ c :=
  ⟨c, (core_op c).symm⟩

theorem core_mono (a b : α) :
    core a ⬝ core (a ⬝ b) = core (a ⬝ b) := by
  obtain ⟨cb, hcb, habs⟩ := RA.pcore_mono a b (core a) (core_spec a)
  rw [core_spec (a ⬝ b)] at hcb
  obtain rfl : core (a ⬝ b) = cb := Option.some.inj hcb
  exact habs

end URA

namespace RAFunctor

theorem incl_map {M : Type u → Type v} [∀ P, RA (M P)] [RAFunctor M] {P Q : Type _}
    (f : P → Q) {a b : M P}
    (h : a ≼ b) :
    map f a ≼ map f b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨map f c, map_op f a c⟩

theorem map_unit {M : Type u → Type v} [∀ P, URA (M P)] [RAFunctor M] {P Q : Type u}
    (f : P → Q) :
    map f (URA.unit : M P) = URA.unit := by
  obtain ⟨x, y, hxy, hx, -⟩ :=
    map_split f (URA.unit : M P) URA.unit (map f URA.unit) (URA.unit_op_left _).symm
      (by rw [URA.unit_op_left]; exact map_valid f _ URA.unit_valid)
  have h := map_pcore f x
  rw [hx, URA.unit_pcore, URA.pcore_eq_unit_of_op_eq_unit hxy.symm] at h
  exact (Option.some.inj h).symm

theorem core_map {M : Type u → Type v} [∀ P, URA (M P)] [RAFunctor M] {P Q : Type _}
    (f : P → Q) (c : M P) : URA.core (map f c) = map f (URA.core c) := by
  have h : RA.pcore (map f c) = some (map f (URA.core c)) := by
    rw [map_pcore, URA.core_spec, Option.map_some]
  have h2 := URA.core_spec (map f c)
  rw [h] at h2
  exact (Option.some.inj h2).symm

end RAFunctor

def Res (M : Type → Type) [∀ P, RA (M P)] [RAFunctor M] (P : Type) : Type :=
  {a : M P // RA.valid a}

namespace Res
variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

def map {P Q : Type} (f : P → Q) (a : Res M P) : Res M Q :=
  ⟨RAFunctor.map f a.val, RAFunctor.map_valid f a.val a.property⟩

@[simp] theorem val_map {P Q : Type} (f : P → Q) (a : Res M P) :
    (a.map f).val = RAFunctor.map f a.val := rfl

end Res

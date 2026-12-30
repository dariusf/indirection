module

public import Indirection.Theory.IrisBase.OFE

@[expose] public section

namespace Indirection.Iris

universe u

class CMRA (α : Type u) extends OFE α where
  pcore : α → Option α
  op : α → α → α
  validN : Nat → α → Prop
  valid : α → Prop
  op_ne : ∀ {n : Nat} (x : α) {y1 y2 : α}, y1 ≡{n}≡ y2 → op x y1 ≡{n}≡ op x y2
  pcore_ne : ∀ {n : Nat} {x y cx : α}, x ≡{n}≡ y → pcore x = some cx →
    ∃ cy, pcore y = some cy ∧ cx ≡{n}≡ cy
  validN_ne : ∀ {n : Nat} {x y : α}, x ≡{n}≡ y → validN n x → validN n y
  valid_iff_validN : ∀ {x : α}, valid x ↔ ∀ n, validN n x
  validN_mono : ∀ {n m : Nat} {x : α}, m ≤ n → validN n x → validN m x
  op_assoc : ∀ x y z : α, op (op x y) z = op x (op y z)
  op_comm : ∀ x y : α, op x y = op y x
  pcore_op : ∀ {x cx : α}, pcore x = some cx → op cx x = x
  pcore_idem : ∀ {x cx : α}, pcore x = some cx → pcore cx = some cx
  pcore_mono : ∀ {x cx : α} (y : α), pcore x = some cx →
    ∃ cy, pcore (op x y) = some (op cx cy)
  validN_op_left : ∀ {n : Nat} {x y : α}, validN n (op x y) → validN n x
  extend : ∀ {n : Nat} {x y1 y2 : α}, validN n x → x ≡{n}≡ op y1 y2 →
    Σ' z1 z2, x = op z1 z2 ∧ z1 ≡{n}≡ y1 ∧ z2 ≡{n}≡ y2

scoped infixl:70 " ⬝ " => CMRA.op

scoped notation:50 "✓{" n "} " x:51 => CMRA.validN n x

class UCMRA (α : Type u) extends CMRA α where
  unit : α
  unit_validN : ∀ n, validN n unit
  unit_op_left : ∀ x : α, op unit x = x
  pcore_unit : pcore unit = some unit

def IncludedN {α : Type u} [CMRA α] (n : Nat) (x y : α) : Prop := ∃ z, y ≡{n}≡ x ⬝ z

scoped notation:50 x:51 " ≼{" n "} " y:51 => IncludedN n x y

def Included {α : Type u} [CMRA α] (x y : α) : Prop := ∃ z, y = x ⬝ z

scoped infix:50 " ≼ " => Included

namespace CMRA

variable {α : Type u} [CMRA α]

theorem includedN_mono {n m : Nat} {x y : α}
    (h1 : m ≤ n)
    (h2 : x ≼{n} y) :
    x ≼{m} y :=
  h2.imp fun _ h => dist_mono h1 h

theorem includedN_trans {n : Nat} {x y z : α}
    (h1 : x ≼{n} y)
    (h2 : y ≼{n} z) :
    x ≼{n} z := by
  obtain ⟨a, h1⟩ := h1
  obtain ⟨b, h2⟩ := h2
  exists a ⬝ b
  rw [← op_assoc, op_comm _ b]
  rw [op_comm] at h2
  exact dist_trans h2 (op_ne b h1)

theorem validN_op_right {n : Nat} {x y : α}
    (h : ✓{n} (x ⬝ y)) :
    ✓{n} y := by
  rw [op_comm] at h
  exact validN_op_left h

theorem validN_of_includedN {n : Nat} {x y : α}
    (h1 : x ≼{n} y)
    (h2 : ✓{n} y) :
    ✓{n} x := by
  obtain ⟨z, h1⟩ := h1
  exact validN_op_left (validN_ne h1 h2)

theorem includedN_op_left {n : Nat} (x y : α) :
    x ≼{n} x ⬝ y :=
  ⟨y, dist_refl _ _⟩

theorem includedN_op_right {n : Nat} (x y : α) :
    y ≼{n} x ⬝ y := by
  exists x
  rw [op_comm]
  exact dist_refl _ _

theorem op_monoN_left {n : Nat} {x y : α} (z : α)
    (h : x ≼{n} y) :
    x ⬝ z ≼{n} y ⬝ z := by
  obtain ⟨w, h⟩ := h
  exists w
  rw [op_assoc, op_comm z w, ← op_assoc, op_comm y, op_comm (x ⬝ w)]
  exact op_ne z h

theorem dist_op_assoc {n : Nat} {x y z a b : α}
    (h1 : x ≡{n}≡ y ⬝ z)
    (h2 : y ≡{n}≡ a ⬝ b) :
    x ≡{n}≡ a ⬝ (b ⬝ z) := by
  apply dist_trans h1
  rw [← op_assoc, op_comm y, op_comm (a ⬝ b)]
  exact op_ne z h2

def opM (a : α) : Option α → α
  | none => a
  | some c => a ⬝ c

def FPUpdate (a : α) (B : α → Prop) : Prop :=
  ∀ n (c : Option α), ✓{n} (opM a c) → ∃ b, B b ∧ ✓{n} (opM b c)

end CMRA

scoped infix:50 " ~~> " => CMRA.FPUpdate

namespace UCMRA

variable {α : Type u} [UCMRA α]

theorem unit_op_right (x : α) :
    x ⬝ unit = x := by
  rw [CMRA.op_comm]
  exact unit_op_left x

theorem includedN_of_dist {n : Nat} {x y : α}
    (h : x ≡{n}≡ y) :
    x ≼{n} y := by
  exists unit
  rw [unit_op_right]
  exact dist_symm h

theorem includedN_refl {n : Nat} (x : α) :
    x ≼{n} x :=
  includedN_of_dist (dist_refl n x)

theorem includedN_of_eq {α : Type u} [UCMRA α] {n : Nat} {x y : α}
    (h : x = y) :
    x ≼{n} y :=
  h ▸ includedN_refl x

def core (x : α) : α := (CMRA.pcore x).getD x

theorem pcore_eq_core (x : α) :
    CMRA.pcore x = some (core x) := by
  obtain ⟨c, h⟩ := CMRA.pcore_mono x (pcore_unit (α := α))
  rw [unit_op_left] at h
  simp only [core, h, Option.getD]

theorem core_op (x : α) :
    core x ⬝ x = x :=
  CMRA.pcore_op (pcore_eq_core x)

theorem core_idem (x : α) :
    core (core x) = core x := by
  have h := CMRA.pcore_idem (pcore_eq_core x)
  rw [pcore_eq_core] at h
  exact Option.some.inj h

theorem core_ne {n : Nat} {x y : α}
    (h : x ≡{n}≡ y) :
    core x ≡{n}≡ core y := by
  obtain ⟨c, hc, h⟩ := CMRA.pcore_ne h (pcore_eq_core x)
  rw [pcore_eq_core] at hc
  exact Option.some.inj hc ▸ h

theorem core_validN {n : Nat} {x : α}
    (h : ✓{n} x) :
    ✓{n} core x := by
  rw [← core_op x] at h
  exact CMRA.validN_op_left h

theorem core_includedN {n : Nat} {x y : α}
    (h : x ≼{n} y) :
    core x ≼{n} core y := by
  obtain ⟨z, h⟩ := h
  obtain ⟨c, hc⟩ := CMRA.pcore_mono z (pcore_eq_core x)
  rw [pcore_eq_core] at hc
  exists c
  exact Option.some.inj hc ▸ core_ne h

end UCMRA

end Indirection.Iris

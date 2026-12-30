module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Finite.Basic
public import Indirection.Theory.IrisBase.CMRA

@[expose] public section

namespace Indirection.Iris

universe u

def Ag (α : Type u) := {s : Set α // s.Nonempty ∧ s.Finite}

namespace Ag
variable {α : Type u}

def mk (a : α) : Ag α := ⟨{a}, ⟨a, rfl⟩, by exact Set.finite_singleton a⟩

def op (a b : Ag α) : Ag α := ⟨a.1 ∪ b.1, a.2.1.inl, by exact a.2.2.union b.2.2⟩

variable [OFE α]

def validN (n : Nat) (a : Ag α) : Prop := ∀ x ∈ a.1, ∀ y ∈ a.1, x ≡{n}≡ y

def valid (a : Ag α) : Prop := ∀ n, validN n a

def dist (n : Nat) (a b : Ag α) : Prop :=
  (∀ x ∈ a.1, ∃ y ∈ b.1, x ≡{n}≡ y) ∧ (∀ y ∈ b.1, ∃ x ∈ a.1, x ≡{n}≡ y)

theorem mem_of_dist {x : α} {s : Set α}
    (hs : s.Finite)
    (h : ∀ n, ∃ y ∈ s, x ≡{n}≡ y) :
    x ∈ s := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨y, hy, _⟩ := h 0
    exact hy
  | @insert z s _ _ ih =>
    by_cases hz : ∀ n, x ≡{n}≡ z
    · exact Or.inl (eq_of_dist hz)
    · obtain ⟨m, hm⟩ := Classical.not_forall.mp hz
      apply Or.inr
      apply ih
      intro n
      obtain ⟨y, hy, hxy⟩ := h (max n m)
      rcases hy with rfl | hy
      · exact absurd (dist_mono (Nat.le_max_right n m) hxy) hm
      · exact ⟨y, hy, dist_mono (Nat.le_max_left n m) hxy⟩

end Ag

instance {α : Type u} [OFE α] : OFE (Ag α) where
  dist := Ag.dist
  dist_refl n a := ⟨fun x hx => ⟨x, hx, dist_refl n x⟩, fun x hx => ⟨x, hx, dist_refl n x⟩⟩
  dist_symm h := by
    constructor
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := h.2 y hy
      exact ⟨x, hx, dist_symm hxy⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := h.1 x hx
      exact ⟨y, hy, dist_symm hxy⟩
  dist_trans h1 h2 := by
    constructor
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := h1.1 x hx
      obtain ⟨z, hz, hyz⟩ := h2.1 y hy
      exact ⟨z, hz, dist_trans hxy hyz⟩
    · intro z hz
      obtain ⟨y, hy, hyz⟩ := h2.2 z hz
      obtain ⟨x, hx, hxy⟩ := h1.2 y hy
      exact ⟨x, hx, dist_trans hxy hyz⟩
  dist_mono hm h := by
    constructor
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := h.1 x hx
      exact ⟨y, hy, dist_mono hm hxy⟩
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := h.2 y hy
      exact ⟨x, hx, dist_mono hm hxy⟩
  eq_of_dist {a b} h := by
    apply Subtype.ext
    apply Set.Subset.antisymm
    · intro x hx
      exact Ag.mem_of_dist b.2.2 fun n => (h n).1 x hx
    · intro y hy
      apply Ag.mem_of_dist a.2.2
      intro n
      obtain ⟨x, hx, hxy⟩ := (h n).2 y hy
      exact ⟨x, hx, dist_symm hxy⟩

instance {α : Type u} [OFE α] : CMRA (Ag α) where
  op := Ag.op
  validN := Ag.validN
  valid := Ag.valid
  pcore a := some a
  op_ne {n} a b1 b2 h := by
    constructor
    · rintro x (hx | hx)
      · exact ⟨x, Or.inl hx, dist_refl n x⟩
      · obtain ⟨y, hy, hxy⟩ := h.1 x hx
        exact ⟨y, Or.inr hy, hxy⟩
    · rintro y (hy | hy)
      · exact ⟨y, Or.inl hy, dist_refl n y⟩
      · obtain ⟨x, hx, hxy⟩ := h.2 y hy
        exact ⟨x, Or.inr hx, hxy⟩
  pcore_ne {n a b c} h hc := by
    cases hc
    exact ⟨b, rfl, h⟩
  validN_ne h hv := by
    intro y1 hy1 y2 hy2
    obtain ⟨x1, hx1, h1⟩ := h.2 y1 hy1
    obtain ⟨x2, hx2, h2⟩ := h.2 y2 hy2
    exact dist_trans (dist_symm h1) (dist_trans (hv x1 hx1 x2 hx2) h2)
  valid_iff_validN := Iff.rfl
  validN_mono hm hv x hx y hy := dist_mono hm (hv x hx y hy)
  op_comm a b := Subtype.ext (Set.union_comm a.1 b.1)
  op_assoc a b c := Subtype.ext (Set.union_assoc a.1 b.1 c.1)
  validN_op_left hv x hx y hy := hv x (Or.inl hx) y (Or.inl hy)
  pcore_op {a c} hc := by
    cases hc
    exact Subtype.ext (Set.union_self a.1)
  pcore_idem hc := by cases hc; rfl
  pcore_mono c hc := by
    cases hc
    exact ⟨c, rfl⟩
  extend {n a b1 b2} hv h := by
    have hl {b : Ag α} (hb : b.1 ⊆ b1.1 ∪ b2.1) : Ag.dist n a b := by
      constructor
      · intro x hx
        obtain ⟨y, hy⟩ := b.2.1
        obtain ⟨z, hz, hzy⟩ := h.2 y (hb hy)
        exact ⟨y, hy, dist_trans (hv x hx z hz) hzy⟩
      · intro y hy
        exact h.2 y (hb hy)
    exact ⟨a, a, Subtype.ext (Set.union_self a.1).symm,
      hl Set.subset_union_left, hl Set.subset_union_right⟩

namespace Ag
variable {α : Type u} [OFE α]

theorem valid_mk (a : α) : CMRA.valid (Ag.mk a) := by
  rintro n x rfl y rfl
  exact dist_refl n _

theorem idem (a : α) : Ag.mk a ⬝ Ag.mk a = Ag.mk a :=
  Subtype.ext (Set.union_self _)

theorem agree {n : Nat} {a b : α} (h : ✓{n} (Ag.mk a ⬝ Ag.mk b)) : a ≡{n}≡ b :=
  h a (Set.mem_union_left _ rfl) b (Set.mem_union_right _ rfl)

def map {P Q : Type u} [OFE P] [OFE Q] (f : P -n> Q) (a : Ag P) : Ag Q :=
  ⟨f '' a.1, a.2.1.image f, by exact a.2.2.image f⟩

theorem map_ne {P Q : Type u} [OFE P] [OFE Q] (f : P -n> Q) {n : Nat} {a b : Ag P}
    (h : a ≡{n}≡ b) :
    map f a ≡{n}≡ map f b := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := h.1 x hx
    exact ⟨f y, Set.mem_image_of_mem f hy, f.ne hxy⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := h.2 y hy
    exact ⟨f x, Set.mem_image_of_mem f hx, f.ne hxy⟩

theorem map_id {P : Type u} [OFE P] : map (Hom.id : P -n> P) = id := by
  funext a; exact Subtype.ext (Set.image_id a.1)

theorem map_comp {P Q R : Type u} [OFE P] [OFE Q] [OFE R] (f : Q -n> R) (g : P -n> Q) :
    map (f.comp g) = map f ∘ map g := by
  funext a; exact Subtype.ext (Set.image_comp f g a.1)

theorem map_op {P Q : Type u} [OFE P] [OFE Q] (f : P -n> Q) (a b : Ag P) :
    map f (a ⬝ b) = map f a ⬝ map f b :=
  Subtype.ext (Set.image_union f a.1 b.1)

theorem map_valid {P Q : Type u} [OFE P] [OFE Q] (f : P -n> Q) {n : Nat} (a : Ag P) :
    ✓{n} a → ✓{n} (map f a) := by
  rintro hv _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact f.ne (hv x hx y hy)

end Ag

theorem Ag.map_pcore {P Q : Type u} [OFE P] [OFE Q] (f : P -n> Q) (a : Ag P) :
    CMRA.pcore (Ag.map f a) = (CMRA.pcore a).map (Ag.map f) := rfl

theorem Ag.map_mk {P Q : Type} [OFE P] [OFE Q] (f : P -n> Q) (a : P) :
    Ag.map f (Ag.mk a) = Ag.mk (f a) := by
  apply Subtype.ext; simp [Ag.map, Ag.mk, Set.image_singleton]

theorem Ag.mem_of_incl {α : Type} [OFE α] {n : Nat} {a : α} {w : Ag α} (h : Ag.mk a ≼{n} w) :
    ∃ x ∈ w.1, x ≡{n}≡ a := by
  obtain ⟨c, h⟩ := h
  exact h.2 a (Set.mem_union_left _ (Set.mem_singleton a))

theorem Ag.incl_valid_eq {α : Type} [OFE α] {n : Nat} {a b : α} {w : Ag α}
    (ha : Ag.mk a ≼{n} w)
    (hb : Ag.mk b ≼{n} w)
    (hv : ✓{n} w) :
    a ≡{n}≡ b := by
  obtain ⟨x, hx, hxa⟩ := Ag.mem_of_incl ha
  obtain ⟨y, hy, hyb⟩ := Ag.mem_of_incl hb
  exact dist_trans (dist_symm hxa) (dist_trans (hv x hx y hy) hyb)

end Indirection.Iris

module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Image
import Indirection.Base.RA
public import Indirection.ProgramLogic.RA.Option

@[expose] public section

namespace Indirection

universe u

/-! ## Agreement

`Ag α` lets many owners share a single immutable value, as long as they all agree on it. -/

def Ag (α : Type u) := {s : Set α // s.Nonempty}

namespace Ag
variable {α : Type u}

def mk (a : α) : Ag α := ⟨{a}, ⟨a, rfl⟩⟩

def op (a b : Ag α) : Ag α := ⟨a.1 ∪ b.1, a.2.inl⟩

def valid (a : Ag α) : Prop := ∃ x, a.1 = {x}

end Ag

instance {α : Type u} : RA (Ag α) where
  op := Ag.op
  valid := Ag.valid
  pcore a := some a
  op_comm a b := Subtype.ext (Set.union_comm a.1 b.1)
  op_assoc a b c := Subtype.ext (Set.union_assoc a.1 b.1 c.1)
  valid_op_left a b h := by
    obtain ⟨x, hx⟩ := h
    have hsub : a.1 ⊆ {x} := by rw [← hx]; exact Set.subset_union_left
    rcases Set.subset_singleton_iff_eq.mp hsub with hem | hs
    · exact absurd hem a.2.ne_empty
    · exact ⟨x, hs⟩
  pcore_op a c hc := by
    cases hc
    exact Subtype.ext (Set.union_self a.1)
  pcore_idem a c hc := by cases hc; rfl
  pcore_mono a c ca hc := by
    refine ⟨Ag.op a c, rfl, ?_⟩
    rw [show ca = a from (Option.some.inj hc).symm]
    refine Subtype.ext ?_
    show a.1 ∪ (a.1 ∪ c.1) = a.1 ∪ c.1
    rw [← Set.union_assoc, Set.union_self]

namespace Ag
variable {α : Type u}

theorem valid_mk (a : α) : RA.valid (Ag.mk a) := ⟨a, rfl⟩

theorem idem (a : α) : Ag.mk a ⬝ Ag.mk a = Ag.mk a :=
  Subtype.ext (Set.union_self _)

theorem agree {a b : α} (h : RA.valid (Ag.mk a ⬝ Ag.mk b)) : a = b := by
  obtain ⟨x, hx⟩ := h
  have hax : a ∈ ({x} : Set α) := by
    rw [← hx]; exact Set.mem_union_left _ rfl
  have hbx : b ∈ ({x} : Set α) := by
    rw [← hx]; exact Set.mem_union_right _ rfl
  rw [Set.mem_singleton_iff] at hax hbx
  rw [hax, hbx]

def map {P Q : Type u} (f : P → Q) (a : Ag P) : Ag Q := ⟨f '' a.1, a.2.image f⟩

theorem map_id {P : Type u} : map (id : P → P) = id := by
  funext a; exact Subtype.ext (Set.image_id a.1)

theorem map_comp {P Q R : Type u} (f : Q → R) (g : P → Q) :
    map (f ∘ g) = map f ∘ map g := by
  funext a; exact Subtype.ext (Set.image_comp f g a.1)

theorem map_op {P Q : Type u} (f : P → Q) (a b : Ag P) :
    map f (a ⬝ b) = map f a ⬝ map f b :=
  Subtype.ext (Set.image_union f a.1 b.1)

theorem map_valid {P Q : Type u} (f : P → Q) (a : Ag P) :
    RA.valid a → RA.valid (map f a) := by
  rintro ⟨x, hx⟩
  exact ⟨f x, by simp only [map, hx, Set.image_singleton]⟩

end Ag

theorem Ag.map_pcore {P Q : Type u} (f : P → Q) (a : Ag P) :
    RA.pcore (Ag.map f a) = (RA.pcore a).map (Ag.map f) := rfl

theorem Ag.map_split {P Q : Type u}
    (f : P → Q) (a : Ag P) (x y : Ag Q)
    (hxy : Ag.map f a = x ⬝ y)
    (hv : RA.valid (x ⬝ y)) :
    ∃ x1 y1, a = x1 ⬝ y1 ∧ Ag.map f x1 = x ∧ Ag.map f y1 = y := by
  obtain ⟨z, hz⟩ := hv
  have hu : x.1 ∪ y.1 = {z} := hz
  have himg : f '' a.1 = {z} := (congrArg Subtype.val hxy).trans hu
  have hx : x.1 = {z} :=
    (Set.subset_singleton_iff_eq.mp (hu ▸ Set.subset_union_left)).resolve_left x.2.ne_empty
  have hy : y.1 = {z} :=
    (Set.subset_singleton_iff_eq.mp (hu ▸ Set.subset_union_right)).resolve_left y.2.ne_empty
  exact ⟨a, a, Subtype.ext (Set.union_self a.1).symm,
    Subtype.ext (by rw [hx]; exact himg), Subtype.ext (by rw [hy]; exact himg)⟩

instance instAgRAFunctor : RAFunctor (Ag : Type u → Type u) where
  map := Ag.map
  map_id := Ag.map_id
  map_comp := Ag.map_comp
  map_op := Ag.map_op
  map_pcore := Ag.map_pcore
  map_valid := Ag.map_valid
  map_split := Ag.map_split

theorem Ag.map_mk {P Q : Type} (f : P → Q) (a : P) :
    Ag.map f (Ag.mk a) = Ag.mk (f a) := by
  apply Subtype.ext; simp [Ag.map, Ag.mk, Set.image_singleton]

theorem Ag.mem_of_incl {α : Type} {a : α} {w : Ag α} (h : Ag.mk a ≼ w) : a ∈ w.1 := by
  obtain ⟨c, rfl⟩ := h
  exact Set.mem_union_left _ (Set.mem_singleton a)

theorem Ag.incl_valid_eq {α : Type} {a b : α} {w : Ag α}
    (ha : Ag.mk a ≼ w)
    (hb : Ag.mk b ≼ w)
    (hv : RA.valid w) :
    a = b := by
  have hma : a ∈ w.1 := Ag.mem_of_incl ha
  have hmb : b ∈ w.1 := Ag.mem_of_incl hb
  obtain ⟨y, hy⟩ := hv
  rw [hy, Set.mem_singleton_iff] at hma hmb
  rw [hma, hmb]

end Indirection

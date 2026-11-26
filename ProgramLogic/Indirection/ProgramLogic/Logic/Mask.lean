module

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
public import Indirection.ProgramLogic.Logic.GHeapWorld

@[expose] public section

namespace Indirection

/-! # Masks, finite or cofinite sets -/

/-- A mask: a finite set of locations, or the complement of one. -/
inductive Mask where
  | fin : Finset Loc → Mask
  | cofin : Finset Loc → Mask
  deriving DecidableEq

namespace Mask

instance : Membership Loc Mask :=
  ⟨fun E ι => match E with | .fin s => ι ∈ s | .cofin s => ι ∉ s⟩

@[simp] theorem mem_fin {s : Finset Loc} {ι : Loc} : ι ∈ Mask.fin s ↔ ι ∈ s := Iff.rfl
@[simp] theorem mem_cofin {s : Finset Loc} {ι : Loc} : ι ∈ Mask.cofin s ↔ ι ∉ s := Iff.rfl

instance (ι : Loc) (E : Mask) : Decidable (ι ∈ E) := by
  cases E <;> simp only [mem_fin, mem_cofin] <;> infer_instance

@[ext] theorem ext {E1 E2 : Mask} (h : ∀ ι, ι ∈ E1 ↔ ι ∈ E2) : E1 = E2 := by
  cases E1 with
  | fin s1 =>
    cases E2 with
    | fin s2 => exact congrArg _ (Finset.ext fun ι => h ι)
    | cofin s2 =>
      obtain ⟨ι, hι⟩ := Infinite.exists_notMem_finset (s1 ∪ s2)
      simp only [Finset.mem_union, not_or] at hι
      exact absurd ((h ι).mpr hι.2) hι.1
  | cofin s1 =>
    cases E2 with
    | fin s2 =>
      obtain ⟨ι, hι⟩ := Infinite.exists_notMem_finset (s1 ∪ s2)
      simp only [Finset.mem_union, not_or] at hι
      exact absurd ((h ι).mp hι.1) hι.2
    | cofin s2 =>
      refine congrArg _ (Finset.ext fun ι => ?_)
      exact not_iff_not.mp (h ι)

instance : EmptyCollection Mask := ⟨.fin ∅⟩
instance : Top Mask := ⟨.cofin ∅⟩
instance : Singleton Loc Mask := ⟨fun ι => .fin {ι}⟩

def union : Mask → Mask → Mask
  | .fin s1, .fin s2 => .fin (s1 ∪ s2)
  | .fin s1, .cofin s2 => .cofin (s2 \ s1)
  | .cofin s1, .fin s2 => .cofin (s1 \ s2)
  | .cofin s1, .cofin s2 => .cofin (s1 ∩ s2)

def inter : Mask → Mask → Mask
  | .fin s1, .fin s2 => .fin (s1 ∩ s2)
  | .fin s1, .cofin s2 => .fin (s1 \ s2)
  | .cofin s1, .fin s2 => .fin (s2 \ s1)
  | .cofin s1, .cofin s2 => .cofin (s1 ∪ s2)

def sdiff : Mask → Mask → Mask
  | .fin s1, .fin s2 => .fin (s1 \ s2)
  | .fin s1, .cofin s2 => .fin (s1 ∩ s2)
  | .cofin s1, .fin s2 => .cofin (s1 ∪ s2)
  | .cofin s1, .cofin s2 => .fin (s2 \ s1)

instance : Union Mask := ⟨union⟩
instance : Inter Mask := ⟨inter⟩
instance : SDiff Mask := ⟨sdiff⟩

theorem union_eq (E1 E2 : Mask) : E1 ∪ E2 = union E1 E2 := rfl
theorem inter_eq (E1 E2 : Mask) : E1 ∩ E2 = inter E1 E2 := rfl
theorem sdiff_eq (E1 E2 : Mask) : E1 \ E2 = sdiff E1 E2 := rfl

@[simp] theorem not_mem_empty (ι : Loc) : ι ∉ (∅ : Mask) := Finset.notMem_empty ι

@[simp] theorem mem_top (ι : Loc) : ι ∈ (⊤ : Mask) := Finset.notMem_empty ι

@[simp] theorem mem_singleton_iff {ι κ : Loc} : ι ∈ ({κ} : Mask) ↔ ι = κ :=
  Finset.mem_singleton

@[simp] theorem mem_union {E1 E2 : Mask} {ι : Loc} : ι ∈ E1 ∪ E2 ↔ ι ∈ E1 ∨ ι ∈ E2 := by
  cases E1 <;> cases E2 <;> simp [union_eq, union] <;> tauto

@[simp] theorem mem_inter {E1 E2 : Mask} {ι : Loc} : ι ∈ E1 ∩ E2 ↔ ι ∈ E1 ∧ ι ∈ E2 := by
  cases E1 <;> cases E2 <;> simp [inter_eq, inter]
  tauto

@[simp] theorem mem_sdiff {E1 E2 : Mask} {ι : Loc} : ι ∈ E1 \ E2 ↔ ι ∈ E1 ∧ ι ∉ E2 := by
  cases E1 <;> cases E2 <;> simp [sdiff_eq, sdiff]
  tauto

def Disj (E1 E2 : Mask) : Prop := ∀ ι, ι ∈ E1 → ι ∈ E2 → False

instance (E1 E2 : Mask) : Decidable (Disj E1 E2) :=
  match E1, E2 with
  | .fin s1, .fin s2 =>
    decidable_of_iff (∀ ι ∈ s1, ι ∉ s2) ⟨fun h ι h1 h2 => h ι h1 h2, fun h ι h1 h2 => h ι h1 h2⟩
  | .fin s1, .cofin s2 =>
    decidable_of_iff (∀ ι ∈ s1, ι ∈ s2) ⟨fun h ι h1 h2 => h2 (h ι h1),
      fun h ι h1 => by by_contra hc; exact h ι h1 hc⟩
  | .cofin s1, .fin s2 =>
    decidable_of_iff (∀ ι ∈ s2, ι ∈ s1) ⟨fun h ι h1 h2 => h1 (h ι h2),
      fun h ι h2 => by by_contra hc; exact h ι hc h2⟩
  | .cofin s1, .cofin s2 =>
    isFalse fun h => by
      obtain ⟨ι, hι⟩ := Infinite.exists_notMem_finset (s1 ∪ s2)
      simp only [Finset.mem_union, not_or] at hι
      exact h ι hι.1 hι.2

theorem Disj.symm {E1 E2 : Mask} (h : Disj E1 E2) : Disj E2 E1 := fun ι h1 h2 => h ι h2 h1

@[simp] theorem disj_empty_left (E : Mask) : Disj ∅ E := fun ι h _ => not_mem_empty ι h
@[simp] theorem disj_empty_right (E : Mask) : Disj E ∅ := fun ι _ h => not_mem_empty ι h

theorem disj_singleton_self (ι : Loc) : ¬ Disj {ι} {ι} :=
  fun h => h ι (mem_singleton_iff.mpr rfl) (mem_singleton_iff.mpr rfl)

theorem disj_union_left {E1 E2 E3 : Mask} :
    Disj (E1 ∪ E2) E3 ↔ Disj E1 E3 ∧ Disj E2 E3 := by
  constructor
  · exact fun h => ⟨fun ι h1 h3 => h ι (mem_union.mpr (Or.inl h1)) h3,
      fun ι h2 h3 => h ι (mem_union.mpr (Or.inr h2)) h3⟩
  · rintro ⟨h1, h2⟩ ι h12 h3
    exact (mem_union.mp h12).elim (fun h => h1 ι h h3) (fun h => h2 ι h h3)

theorem disj_union_right {E1 E2 E3 : Mask} :
    Disj E1 (E2 ∪ E3) ↔ Disj E1 E2 ∧ Disj E1 E3 := by
  constructor
  · exact fun h => ⟨fun ι h1 h2 => h ι h1 (mem_union.mpr (Or.inl h2)),
      fun ι h1 h3 => h ι h1 (mem_union.mpr (Or.inr h3))⟩
  · rintro ⟨h2, h3⟩ ι h1 h23
    exact (mem_union.mp h23).elim (h2 ι h1) (h3 ι h1)

theorem sdiff_union_of_mem {E : Mask} {ι : Loc} (h : ι ∈ E) : (E \ {ι}) ∪ {ι} = E := by
  ext κ
  simp only [mem_union, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro (⟨hk, _⟩ | rfl) <;> assumption
  · intro hk; by_cases hkι : κ = ι
    · exact Or.inr hkι
    · exact Or.inl ⟨hk, hkι⟩

theorem disj_sdiff_singleton (E : Mask) (ι : Loc) : Disj (E \ {ι}) {ι} :=
  fun _ h1 h2 => (mem_sdiff.mp h1).2 h2

theorem union_comm (E1 E2 : Mask) : E1 ∪ E2 = E2 ∪ E1 := by
  ext ι; simp only [mem_union]; exact Or.comm

theorem union_assoc (E1 E2 E3 : Mask) : (E1 ∪ E2) ∪ E3 = E1 ∪ (E2 ∪ E3) := by
  ext ι; simp only [mem_union]; exact or_assoc

@[simp] theorem union_empty (E : Mask) : E ∪ ∅ = E := by
  ext ι; simp only [mem_union, not_mem_empty, or_false]

def ofList (S : List Loc) : Mask := .fin S.toFinset

@[simp] theorem mem_ofList {S : List Loc} {ι : Loc} : ι ∈ ofList S ↔ ι ∈ S := by
  simp only [ofList, mem_fin, List.mem_toFinset]

theorem sdiff_ofList_cons (E : Mask) (ι : Loc) (S : List Loc) :
    E \ ofList (ι :: S) = (E \ ofList S) \ {ι} := by
  ext κ
  simp only [mem_sdiff, mem_ofList, mem_singleton_iff, List.mem_cons]
  tauto

def fresh (S : List Loc) : Mask := ⊤ \ ofList S

@[simp] theorem mem_fresh {S : List Loc} {ι : Loc} : ι ∈ fresh S ↔ ι ∉ S := by
  simp only [fresh, mem_sdiff, mem_top, mem_ofList, true_and]

theorem fresh_cons (ι : Loc) (S : List Loc) : fresh (ι :: S) = fresh S \ {ι} :=
  sdiff_ofList_cons ⊤ ι S

theorem union_sdiff_of_subset {E1 E2 : Mask} (h : ∀ ι, ι ∈ E1 → ι ∈ E2) :
    E1 ∪ (E2 \ E1) = E2 := by
  ext ι
  simp only [mem_union, mem_sdiff]
  constructor
  · rintro (h1 | ⟨h2, _⟩)
    · exact h ι h1
    · exact h2
  · intro h2; by_cases h1 : ι ∈ E1
    · exact Or.inl h1
    · exact Or.inr ⟨h2, h1⟩

theorem disj_sdiff_self (E1 E2 : Mask) : Disj E1 (E2 \ E1) :=
  fun _ h1 h2 => (mem_sdiff.mp h2).2 h1

def Cofinite : Mask → Prop
  | .fin _ => False
  | .cofin _ => True

theorem cofinite_top : Cofinite ⊤ := trivial

theorem exists_fresh {E : Mask} (h : Cofinite E) (F : Finset Loc) :
    ∃ ι, ι ∈ E ∧ ι ∉ F := by
  cases E with
  | fin _ => exact absurd h id
  | cofin s =>
    obtain ⟨ι, hι⟩ := Infinite.exists_notMem_finset (s ∪ F)
    simp only [Finset.mem_union, not_or] at hι
    exact ⟨ι, hι.1, hι.2⟩

end Mask
end Indirection

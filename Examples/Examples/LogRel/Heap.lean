import Examples.LogRel.Lang
import Sep.FinmapExt
import Mathlib.Data.Finset.Sort
import Sep.FmapTactics

open Autosubst2

namespace LogRel

abbrev CTm : Type := Tm 0

abbrev Loc : Type := Nat

abbrev Heap : Type := Finmap fun _ : Loc => Option CTm

def liveVal (h : Heap) (l : Loc) (v : CTm) : Prop := h.lookup l = some (some v)

def live (h : Heap) (l : Loc) : Prop := ∃ v, h.lookup l = some (some v)

theorem live_iff {h : Heap} {l : Loc} :
    live h l ↔ ∃ v, h.lookup l = some (some v) := Iff.rfl

def fresh (h : Heap) : Loc := (h.keys.sup id) + 1

theorem mem_lt_fresh {h : Heap} {l : Loc} (hl : l ∈ h) : l < fresh h := by
  have hkey : l ∈ h.keys := Finmap.mem_keys.mpr hl
  have hle : l ≤ h.keys.sup id := Finset.le_sup (f := id) hkey
  exact Nat.lt_succ_of_le hle

theorem fresh_notMem (h : Heap) : fresh h ∉ h := by
  intro hm
  exact (Nat.lt_irrefl _) (mem_lt_fresh hm)

theorem fresh_spec (h : Heap) : h.lookup (fresh h) = none :=
  Finmap.lookup_eq_none.mpr (fresh_notMem h)

theorem fresh_not_live (h : Heap) : ¬ live h (fresh h) := by
  rintro ⟨v, hv⟩; rw [fresh_spec] at hv; simp at hv

def keyList (h : Heap) : List Loc := h.keys.sort (· ≤ ·)

@[simp] theorem mem_keyList {h : Heap} {l : Loc} : l ∈ keyList h ↔ l ∈ h := by
  rw [keyList, Finset.mem_sort, Finmap.mem_keys]

@[simp] theorem keyList_empty : keyList (∅ : Heap) = [] := by
  simp [keyList, Finmap.keys_empty]

theorem keyList_nodup (h : Heap) : (keyList h).Nodup := Finset.sort_nodup _ _

theorem keyList_singleton (l : Loc) (x : Option CTm) :
    keyList (Finmap.singleton l x) = [l] := by
  rw [keyList, Finmap.keys_singleton, Finset.sort_singleton]

theorem update_eq_single_union {h : Heap} {l : Loc} (x : Option CTm) (hl : l ∉ h) :
    h.insert l x = Finmap.singleton l x ∪ h := by
  apply Finmap.ext_lookup; intro l'
  by_cases hll : l' = l
  · subst hll
    rw [Finmap.lookup_insert]
    rw [Finmap.lookup_union_left (by simp), Finmap.lookup_singleton_eq]
  · rw [Finmap.lookup_insert_of_ne _ hll]
    rw [Finmap.lookup_union_right (by simp [hll])]

end LogRel

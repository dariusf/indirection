module

public import Indirection.ProgramLogic.RA.Map
public import Indirection.ProgramLogic.RA.Ag

public section

namespace Indirection

variable {K : Type} [DecidableEq K]

/-! ## Finite set RA, using maps of `Ag Unit` -/

abbrev RASet (K : Type) := RAMap K (Ag Unit)

namespace RASet

def ofList (S : List K) : RASet K :=
  S.foldr (fun ι m => RAMap.single ι (Ag.mk ()) ⬝ m) 0

private theorem ofList_mem : ∀ {S : List K} {ι : K}, ι ∈ S → (ofList S).lookup ι ≠ none
  | ι' :: S', ι, hmem => by
    simp only [ofList, List.foldr_cons]
    rw [RAMap.op_apply]
    by_cases h : ι = ι'
    · subst h
      rw [RAMap.single_same]
      intro hcon
      rw [OptionRA.op_eq_none] at hcon
      exact absurd hcon.1 (by simp)
    · rw [RAMap.single_ne _ h, OptionRA.op_none_left]
      exact ofList_mem ((List.mem_cons.mp hmem).resolve_left h)

private theorem ofList_not_mem : ∀ {S : List K} {ι : K}, ι ∉ S → (ofList S).lookup ι = none
  | [], _, _ => rfl
  | ι' :: S', ι, hnmem => by
    simp only [ofList, List.foldr_cons]
    have hne : ι ≠ ι' := fun h => hnmem (by rw [h]; exact List.mem_cons_self)
    rw [RAMap.op_apply, RAMap.single_ne _ hne, OptionRA.op_none_left]
    exact ofList_not_mem (fun h => hnmem (List.mem_cons_of_mem _ h))

theorem lookup_ofList_ne_none {S : List K} {ι : K} : (ofList S).lookup ι ≠ none ↔ ι ∈ S :=
  ⟨fun h => by by_contra hn; exact h (ofList_not_mem hn), ofList_mem⟩

theorem ofList_cons_eq {S : List K} {ι : K} (hfresh : (ofList S).lookup ι = none) :
    (ofList S).insert ι (Ag.mk ()) = ofList (ι :: S) :=
  RAMap.insert_eq_op_single hfresh

end RASet

end Indirection

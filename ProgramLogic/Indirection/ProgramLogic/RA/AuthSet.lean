module

public import Indirection.ProgramLogic.RA.Set
public import Indirection.ProgramLogic.RA.AuthMap

public section

namespace Indirection

variable {K : Type} [DecidableEq K]

abbrev AuthSet (K : Type) [DecidableEq K] := Auth (RASet K)

namespace AuthSet

theorem frag_mem (σ : RASet K) (ι : K)
    (h : RA.valid (Auth.auth σ ⬝ Auth.frag (RAMap.single ι (Ag.mk ())))) :
    σ.lookup ι ≠ none :=
  AuthMap.frag_mem σ ι (Ag.mk ()) h

theorem alloc (S : List K) (ι : K) (hfresh : (RASet.ofList S).lookup ι = none) :
    Auth.auth (RASet.ofList S) ~~>
      (· = Auth.auth (RASet.ofList (ι :: S)) ⬝ Auth.frag (RAMap.single ι (Ag.mk ()))) := by
  have h := AuthMap.alloc_at_gen (RASet.ofList S) ι (Ag.mk ()) hfresh (Ag.valid_mk ())
  rwa [RASet.ofList_cons_eq hfresh] at h

end AuthSet

end Indirection

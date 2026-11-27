module

import Indirection.ProgramLogic.Logic.Own
public import Indirection.ProgramLogic.Logic.GhostMap
import Indirection.ProgramLogic.GhostState
import Indirection.ProgramLogic.RA.AuthSet
import Indirection.ProgramLogic.Logic.Sep

public section

open scoped Classical

namespace Indirection

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

/-! ## Propositions in the heap -/
section SavedProp

variable [InG M InvF]

def invCellOf (P : HPred M) : ∀ n, M (RawPredAt M n) :=
  fun n => InG.inj (F := InvF) (Ag.mk (stratify n P.1))

theorem invCellOf_coherent (P : HPred M) : Coherent (invCellOf P) := by
  intro n
  show RAFunctor.map (·.1) (InG.inj (F := InvF) (Ag.mk (stratify (n + 1) P.1)))
    = InG.inj (F := InvF) (Ag.mk (stratify n P.1))
  rw [InG.map_inj (M := M) (F := InvF)]
  show InG.inj (F := InvF) (Ag.map (·.1) (Ag.mk (stratify (n + 1) P.1))) = _
  rw [Ag.map_mk]
  rfl

theorem pcore_invCellOf (P : HPred M) (n : ℕ) :
    RA.pcore (invCellOf P n) = some (invCellOf P n) :=
  InG.pcore_inj_eq_self (F := InvF) (a := Ag.mk (stratify n P.1)) rfl

def ownInvP (ι : Loc) (P : HPred M) : HPred M :=
  ownCell ι (invCellOf P) (invCellOf_coherent P)

theorem ownInvP_iff {ι : Loc} {P : HPred M} {k : Knot M} :
    ownInvP ι P k ↔
      ∃ c, Finmap.lookup ι k.val.2 = some c ∧ RA.inclEq (invCellOf P k.val.1) c :=
  ownCell_iff

theorem agreeAt_ownInvP {ι : Loc} {P Q : HPred M} {n : ℕ}
    (h : AgreeLt n P Q) :
    AgreeAt n (ownInvP (M := M) ι P) (ownInvP (M := M) ι Q) := by
  intro k hk
  have hc : invCellOf P k.level = invCellOf Q k.level := by
    show InG.inj (F := InvF) (Ag.mk (stratify k.level P.1)) = _
    rw [stratify_ext (fun k1 hk1 => propext (h k1 (Nat.lt_of_lt_of_le hk1 hk)))]
    rfl
  rw [ownInvP_iff, ownInvP_iff, hc]

theorem persistent_ownInvP {ι : Loc} {P : HPred M} :
    Persistent (ownInvP ι P) :=
  persistent_ownCell (pcore_invCellOf P)

theorem ownInvP_dup {ι : Loc} {P : HPred M} :
    ownInvP ι P ⊢ (ownInvP ι P ∗ ownInvP ι P) :=
  (persistent_ownInvP (M := M)).dup

theorem ownInvP_approx_eq {ι : Loc} {P Q : HPred M} {k : Knot M}
    (hP : ownInvP ι P k) (hQ : ownInvP ι Q k) :
    approx k.level P.1 = approx k.level Q.1 := by
  obtain ⟨cP, hcP, hinP⟩ := ownInvP_iff.mp hP
  obtain ⟨cQ, hcQ, hinQ⟩ := ownInvP_iff.mp hQ
  rw [hcP] at hcQ
  obtain rfl := Option.some.inj hcQ
  have hvc : RA.valid cP := RAMap.valid_lookup k.property hcP
  obtain ⟨b, hbP, hiP⟩ :=
    InG.inj_incl (F := InvF)
      (RA.incl_of_inclEq_of_pcore_eq hinP (pcore_invCellOf P k.level)) hvc
  obtain ⟨b2, hbQ, hiQ⟩ :=
    InG.inj_incl (F := InvF)
      (RA.incl_of_inclEq_of_pcore_eq hinQ (pcore_invCellOf Q k.level)) hvc
  have hvb : RA.valid b := (InG.valid_inj (F := InvF) b).mp (hbP ▸ hvc)
  obtain rfl : b2 = b := InG.inj_injective (F := InvF) b2 b (hbQ.symm.trans hbP)
  have hs : stratify k.level P.1 = stratify k.level Q.1 :=
    Ag.incl_valid_eq hiP hiQ hvb
  have heq := approx_unstratify_stratify (M := GHeap M) k.level
  calc approx k.level P.1 = unstratify k.level (stratify k.level P.1) := congrFun heq (P.1 : RawPred (GHeap M))
    _ = unstratify k.level (stratify k.level Q.1) := by rw [hs]
    _ = approx k.level Q.1 := (congrFun heq (Q.1 : RawPred (GHeap M))).symm

theorem ownInvP_agree {ι : Loc} {P Q : HPred M} :
    (ownInvP ι P ∗ ownInvP ι Q) ⊢ (▷ (P ≡ₕ Q)) := by
  rintro k hk k1 hl k2 hk2
  have hPk : ownInvP ι P k := sep_weaken_r k hk
  have hQk : ownInvP ι Q k := sep_weaken_l k hk
  have hlt : k2.level < k.level := Nat.lt_of_le_of_lt hk2 (laterR_level hl)
  have h := congrFun (ownInvP_approx_eq hPk hQk) k2
  have h1 : approx k.level P.1 k2 = P.1 k2 := approx_lt hlt
  have h2 : approx k.level Q.1 k2 = Q.1 k2 := approx_lt hlt
  rw [h1, h2] at h
  exact Iff.of_eq h

theorem ownInvP_agree_later {ι : Loc} {P Q : HPred M} :
    (ownInvP ι P ∗ (ownInvP ι Q ∗ ▷ Q)) ⊢ (ownInvP ι P ∗ ▷ P) := by
  refine (sepConj_mono_l (ownInvP_dup (ι := ι) (P := P))).trans ?_
  refine (entails_of_eq (show
      ((ownInvP ι P ∗ ownInvP ι P) ∗ (ownInvP ι Q ∗ ▷ Q)) =
        (ownInvP (M := M) ι P ∗ ((ownInvP ι P ∗ ownInvP ι Q) ∗ ▷ Q)) by sep_ac)).trans ?_
  exact sepConj_mono_r ((sepConj_mono_l ownInvP_agree).trans later_agree_elim)

theorem ownInvP_alloc {P : HPred M} (F : Finset Loc) :
    (▷ P) ⊢ |==> (∃ₛ ι, ⌜ι ∉ F⌝ ∗
      ((▷ P) ∗ (ownInvP ι P ∗ ownInvP ι P))) := by
  have halloc := ownCell_alloc (M := M) F (invCellOf_coherent P)
    (fun n => (InG.valid_inj (F := InvF) (Ag.mk (stratify n P.1))).mpr (Ag.valid_mk _))
  refine sepConj_emp_l_mpr.trans ((sepConj_mono halloc entails_refl).trans ?_)
  refine bupd_frame_r.trans (bupd_mono ?_)
  refine (entails_of_eq sepConj_ex_r).trans (HPred.ex_elim fun ι => ?_)
  refine sepConj_assoc_mp.trans (sepConj_pure_elim_l fun hfresh => ?_)
  refine entails.trans ?_ (HPred.ex_intro
    (f := fun ι => ⌜ι ∉ F⌝ ∗ ((▷ P) ∗ (ownInvP ι P ∗ ownInvP ι P))) ι)
  refine sepConj_pure_intro_l hfresh ?_
  exact sepConj_comm_mp.trans (sepConj_mono entails_refl ownInvP_dup)

end SavedProp

/-! ## The registry -/
section Registry

variable [InG M RegF]

abbrev regAuth (σ : RASet Loc) : HPred M := mapAuth γreg σ

abbrev regFrag (ι : Loc) : HPred M := mapFrag γreg ι (Ag.mk ())

theorem persistent_regFrag {ι : Loc} :
    Persistent (regFrag (M := M) ι) :=
  persistent_mapFrag_ag

theorem regFrag_dup {ι : Loc} :
    regFrag (M := M) ι ⊢ (regFrag ι ∗ regFrag ι) :=
  mapFrag_ag_dup

theorem reg_mem {S : List Loc} {ι : Loc} :
    (regAuth (M := M) (RASet.ofList S) ∗ regFrag ι) ⊢ ⌜ι ∈ S⌝ := by
  intro k h
  exact RASet.lookup_ofList_ne_none.mp (AuthSet.frag_mem _ ι (mapAuth_frag_valid k h))

theorem regAuth_alloc {S : List Loc} {ι : Loc} (hfresh : (RASet.ofList S).lookup ι = none) :
    regAuth (M := M) (RASet.ofList S) ⊢ |==> (regAuth (RASet.ofList (ι :: S)) ∗ regFrag ι) :=
  (own_bupd_eq (AuthSet.alloc S ι hfresh)).trans (bupd_mono (entails_of_eq own_op))

end Registry

section Inv
variable [InG M InvF] [InG M RegF]

/-- The invariant assertion -/
@[expose] def ownInv (ι : Loc) (P : HPred M) : HPred M :=
  ownInvP ι P ∗ regFrag ι

theorem ownInv_dup {ι : Loc} {P : HPred M} :
    ownInv (M := M) ι P ⊢ (ownInv ι P ∗ ownInv ι P) := by
  unfold ownInv
  exact entails.trans (sepConj_mono (ownInvP_dup (M := M)) regFrag_dup)
    (entails_of_eq (by sep_ac))

theorem ownInv_persistently {ι : Loc} {P : HPred M} :
    ownInv (M := M) ι P ⊢ (□ ownInv ι P) :=
  (HPred.and_intro
    (entails.trans sep_weaken_r persistent_ownInvP.intro)
    (entails.trans sep_weaken_l persistent_regFrag.intro)).trans
    persistently_and_sep

end Inv

syntax:max "inv " term:max ppSpace term:max : term
macro_rules | `(inv $ι $P) => `(Indirection.ownInv $ι $P)

@[app_unexpander Indirection.ownInv]
meta def unexpandOwnInv : Lean.PrettyPrinter.Unexpander
  | `($_ $ι $P) => `(inv $ι $P)
  | _ => throw ()

end Indirection

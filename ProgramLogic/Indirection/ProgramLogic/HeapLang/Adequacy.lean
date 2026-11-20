import Indirection.ProgramLogic.Adequacy
import Indirection.ProgramLogic.HeapLang.Rules

open scoped SepLogic

namespace Indirection

open Language

namespace Adequacy

local notation "wp" => (Indirection.wp (Expr := Expr))

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]
variable [InG M InvF] [InG M RegF] [InG M MaskF] [InG M (HeapF Val)]
variable {s : Bool}

private abbrev heapCell (σ0 f : PHeap) (n : ℕ) : M (RawPredAt M n) :=
  constCellOf (A := AuthMap Loc (Ex Val)) (Auth.auth σ0 ⬝ Auth.frag f) n

private abbrev enCell (n : ℕ) : M (RawPredAt M n) :=
  constCellOf (A := DisjMask) (DisjMask.mask (⊤ : Mask)) n

private abbrev regCell (n : ℕ) : M (RawPredAt M n) :=
  constCellOf (A := AuthSet Loc) (Auth.auth (RASet.ofList ([] : List Loc))) n

private abbrev disCell (n : ℕ) : M (RawPredAt M n) :=
  constCellOf (A := DisjMask) (DisjMask.mask (Mask.fresh ([] : List Loc))) n

private abbrev disWorld (n : ℕ) : GHeap M (RawPredAt M n) :=
  RAMap.single γdis (disCell n)

private abbrev regWorld (n : ℕ) : GHeap M (RawPredAt M n) :=
  Finmap.insert γreg (regCell n) (disWorld n)

private abbrev enWorld (n : ℕ) : GHeap M (RawPredAt M n) :=
  Finmap.insert γen (enCell n) (regWorld n)

theorem initial_world_frag (σ0 f : PHeap) (m : ℕ)
    (hf : RA.valid (Auth.auth σ0 ⬝ Auth.frag f)) :
    ∃ k : Knot M, m < k.level ∧
      ((stInterp σ0 ∗ wsat ∗ ownEn ⊤) ∗ ownHeap (Auth.frag f)) k := by
  have hvH : RA.valid
      (Finmap.insert γheap (heapCell σ0 f (m + 1)) (enWorld (m + 1))
        : GHeap M (RawPredAt M (m + 1))) := by
    refine RAMap.valid_insert (RAMap.valid_insert (RAMap.valid_insert ?_ ?_) ?_) ?_
    · refine RAMap.valid_of_lookup fun l a hla => ?_
      by_cases hl : l = γdis
      · subst hl; rw [RAMap.single_same] at hla; cases hla
        exact (constCellOf_valid (A := DisjMask)).mpr (DisjMask.valid_mask _)
      · rw [RAMap.single_ne _ hl] at hla; cases hla
    · exact (constCellOf_valid (A := AuthSet Loc)).mpr
        (Auth.auth_valid (a := (0 : RAMap Loc (Ag Unit))) URA.unit_valid)
    · exact (constCellOf_valid (A := DisjMask)).mpr (DisjMask.valid_mask _)
    · exact (constCellOf_valid (A := AuthMap Loc (Ex Val))).mpr hf
  have hRegNone : Finmap.lookup γreg (disWorld (M := M) (m + 1)) = none :=
    RAMap.single_ne _ (by decide)
  have hEnNone : Finmap.lookup γen (regWorld (M := M) (m + 1)) = none := by
    rw [Finmap.lookup_insert_of_ne _ (by decide : γen ≠ γreg),
      RAMap.single_ne _ (by decide : γen ≠ γdis)]
  have hHeapNone : Finmap.lookup γheap (enWorld (M := M) (m + 1)) = none := by
    rw [Finmap.lookup_insert_of_ne _ (by decide : γheap ≠ γen),
      Finmap.lookup_insert_of_ne _ (by decide : γheap ≠ γreg),
      RAMap.single_ne _ (by decide : γheap ≠ γdis)]
  have j3 := RAMap.insert_eq_op_single (a := regCell (M := M) (m + 1)) hRegNone
  have j2 := RAMap.insert_eq_op_single (a := enCell (M := M) (m + 1)) hEnNone
  have j1 := RAMap.insert_eq_op_single (a := heapCell (M := M) σ0 f (m + 1)) hHeapNone
  have jTop := ((j1.trans (congrArg (RA.op _) j2)).trans
      (congrArg (RA.op _) (RA.op_comm _ _))).trans
    (RA.op_assoc _ _ _).symm
  refine ⟨Knot.mk' _ hvH, Nat.lt_succ_self m, ?_⟩
  have hbase : ((ownHeap (Auth.auth σ0 ⬝ Auth.frag f) ∗ wsat) ∗ ownEn ⊤)
      (Knot.mk' _ hvH) := by
    refine sepConj.intro _ _ jTop ?_ (own_singleton _)
    refine sepConj.intro (RAMap.single γheap (heapCell σ0 f (m + 1))) (regWorld (m + 1))
      rfl (own_singleton _) ?_
    refine ⟨([] : List Loc), sepConj.intro _
      (∅ : Finmap fun _ : Loc => M (RawPredAt M (m + 1)))
      (RAMap.op_zero _).symm
      (sepConj.intro _ _ j3 (own_singleton _) (own_singleton _)) trivial⟩
  refine (?_ : ((ownHeap (Auth.auth σ0 ⬝ Auth.frag f) ∗ wsat) ∗ ownEn ⊤) ⊢
      ((stInterp σ0 ∗ wsat ∗ ownEn ⊤) ∗ ownHeap (Auth.frag f))) _ hbase
  grw [ownHeap_split]
  show (((stInterp σ0 ∗ ownHeap (Auth.frag f)) ∗ wsat) ∗ ownEn ⊤) ⊢ _
  exact entails_of_eq (by sep_ac)

private theorem adequacy_alloc {e : Expr} {σ0 : PHeap} {φ : Val → Prop} {f : PHeap}
    (halloc : ((stInterp σ0 : HPred M) ∗ ownHeap (Auth.frag f)) ⊢
      |={⊤}=> (stInterp σ0 ∗ wp s ⊤ e (fun w => prop (φ w)))) :
    ((stInterp σ0 ∗ wsat ∗ ownEn ⊤ : HPred M) ∗ ownHeap (Auth.frag f)) ⊢
      bupd0 ((stInterp σ0 ∗ wsat ∗ ownEn ⊤) ∗ wp s ⊤ e (fun w => prop (φ w))) := by
  sl_perm ((stInterp σ0 ∗ ownHeap (Auth.frag f)) ∗ wsat ∗ ownEn ⊤)
  grw [halloc, fupd_wand]
  exact bupd0_mono (entails_of_eq (by sep_ac))

theorem wp_adequacy {e : Expr} {σ0 σ : PHeap} {v : Val} {rest : List Expr}
    {φ : Val → Prop} {f : PHeap} {m : ℕ}
    (halloc : ((stInterp σ0 : HPred M) ∗ ownHeap (Auth.frag f)) ⊢
      |={⊤}=> (stInterp σ0 ∗ wp s ⊤ e (fun w => prop (φ w))))
    (hf : RA.valid (Auth.auth σ0 ⬝ Auth.frag f))
    (hsteps : PoolStepsN m [e] σ0 (.val v :: rest) σ) : φ v := by
  obtain ⟨k, hlev, hk⟩ := initial_world_frag (M := M) σ0 f m hf
  exact pool_adequacy_post (s := s) (Init := ownHeap (Auth.frag f)) hk
    (adequacy_alloc halloc) hsteps hlev rfl

theorem wp_adequacy_safe {e : Expr} {σ0 σ : PHeap} {T : List Expr} {ei : Expr}
    {φ : Val → Prop} {f : PHeap} {m : ℕ}
    (halloc : ((stInterp σ0 : HPred M) ∗ ownHeap (Auth.frag f)) ⊢
      |={⊤}=> (stInterp σ0 ∗ wp true ⊤ e (fun w => prop (φ w))))
    (hf : RA.valid (Auth.auth σ0 ⬝ Auth.frag f))
    (hsteps : PoolStepsN m [e] σ0 T σ) (hin : ei ∈ T) :
    (∃ w, ei = .val w) ∨ reducible ei σ := by
  obtain ⟨k, hlev, hk⟩ := initial_world_frag (M := M) σ0 f m hf
  exact pool_adequacy_safe (Init := ownHeap (Auth.frag f)) hk
    (adequacy_alloc halloc) hsteps hlev hin

/-! ## Triple-level adequacy -/

/-- Main result -/
theorem hoare_adequacy {P : HPred M} {e : Expr} {σ0 σ : PHeap} {v : Val}
    {rest : List Expr} {φ : Val → Prop} {f : PHeap} {m : ℕ}
    (htriple : (emp : HPred M) ⊢ {{P}} e {{w. prop (φ w)}})
    (halloc : (stInterp σ0 ∗ ownHeap (Auth.frag f)) ⊢ |={⊤}=> (stInterp σ0 ∗ P))
    (hf : RA.valid (Auth.auth σ0 ⬝ Auth.frag f))
    (hsteps : PoolStepsN m [e] σ0 (.val v :: rest) σ) : φ v :=
  wp_adequacy (halloc.trans (fupd_mono (sepConj_mono entails_refl (wp_of_hoare htriple))))
    hf hsteps

theorem hoare_adequacy_emp {e : Expr} {σ0 σ : PHeap} {v : Val} {rest : List Expr}
    {φ : Val → Prop} {m : ℕ}
    (htriple : (emp : HPred M) ⊢ {{(emp : HPred M)}} e {{w. prop (φ w)}})
    (hσ0 : RA.valid σ0)
    (hsteps : PoolStepsN m [e] σ0 (.val v :: rest) σ) : φ v := by
  refine hoare_adequacy (P := emp) (f := 0) htriple ?_ ?_ hsteps
  · grw [← fupd_intro]
    grw [← sepStar_emp_r_mpr]
    rw [stInterp_eq, mapAuth]
    unfold Indirection.ownHeap
    grw [entails_of_eq own_op.symm]
    rw [AuthMap.auth_op_frag_zero]
  · rw [AuthMap.auth_op_frag_zero]; exact Auth.auth_valid hσ0

theorem hoare_adequacy_safe {P : HPred M} {e : Expr} {σ0 σ : PHeap}
    {T : List Expr} {ei : Expr} {φ : Val → Prop} {f : PHeap} {m : ℕ}
    (htriple : (emp : HPred M) ⊢ {{P}} e {{w. prop (φ w)}})
    (halloc : (stInterp σ0 ∗ ownHeap (Auth.frag f)) ⊢ |={⊤}=> (stInterp σ0 ∗ P))
    (hf : RA.valid (Auth.auth σ0 ⬝ Auth.frag f))
    (hsteps : PoolStepsN m [e] σ0 T σ) (hin : ei ∈ T) :
    (∃ w, ei = .val w) ∨ reducible ei σ :=
  wp_adequacy_safe (halloc.trans (fupd_mono (sepConj_mono entails_refl (wp_of_hoare htriple))))
    hf hsteps hin

end Adequacy

end Indirection

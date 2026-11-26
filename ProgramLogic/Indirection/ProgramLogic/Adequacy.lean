module

public import Indirection.ProgramLogic.Wp

public section

open scoped SepLogic

namespace Indirection

open Language Wp

namespace Adequacy

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]
variable {Expr Val State Ctx : Type} [Language Expr Val State Ctx] [StateInterp State M]
variable [InG M InvF] [InG M RegF] [InG M MaskF]
variable {E E1 E2 : Mask} {s : Bool}

theorem forkWPs_append (l1 l2 : List Expr) :
    forkWPs (wp (M := M) s) (l1 ++ l2) = (forkWPs (wp s) l1 ∗ forkWPs (wp s) l2) := by
  simp only [forkWPs, List.map_append, sepAll_append]
  rfl

theorem forkWPs_pull (ts1 ts2 : List Expr) (e : Expr) :
    forkWPs (wp (M := M) s) (ts1 ++ e :: ts2) =
      (wp s ⊤ e (fun _ => Trueₕ) ∗ (forkWPs (wp s) ts1 ∗ forkWPs (wp s) ts2)) := by
  rw [forkWPs_append, forkWPs_cons]
  sep_ac

private theorem wp_step_fork_frame {e : Expr} {σ : State} {e1 : Expr} {σ1 : State}
    {fs : List Expr} {Φ : Val → HPred M} {R : HPred M} {k : Knot M}
    {m : ℕ} (hstep : step e σ e1 σ1 fs)
    (hk : (((stInterp σ ∗ wsat ∗ ownEn ⊤) ∗ wp s ⊤ e Φ) ∗ R) k) (hlev : k.level = m + 2) :
    ∃ k', k'.level = m + 1 ∧
      (R ∗ ((stInterp σ1 ∗ wsat ∗ ownEn ⊤) ∗ wp s ⊤ e1 Φ ∗ forkWPs (wp s) fs)) k' := by
  have hnv : toVal e = none := step_nonval hstep
  have hBodyR : (((stInterp σ ∗ wsat ∗ ownEn ⊤) ∗ wp s ⊤ e Φ) ∗ R) ⊢
      bupd0 (stepPreserve e σ (fun e' σ' fs => R ∗ stepPost (wp s) ⊤ Φ e' σ' fs)) :=
    (sepConj_mono (wp_nonval_elim hnv) entails_refl).trans <| sepConj_comm_mp.trans <|
      bupd0_frame.trans <| bupd0_mono <|
        (sepConj_mono HPred.later_intro HPred.and_elim_r).trans stepPreserve_frame
  obtain ⟨kw1, hlev1, hRB⟩ := bupd0_extract_level (hBodyR k hk) (by rw [hlev]; omega)
  have hInner := hRB e1 σ1 fs kw1 (necR_ext_refl kw1) hstep
  obtain ⟨kw2, hlev2, hProd⟩ := bupd_later_bupd0_extract hInner (by rw [hlev1]; exact hlev)
  exact ⟨kw2, hlev2, hProd⟩

def poolWP (s : Bool) (T : List Expr)
    (Φ : Val → HPred M) : HPred M :=
  match T with
  | [] => emp
  | e :: rest => wp s ⊤ e Φ ∗ forkWPs (wp s) rest

private theorem forkWPs_reassemble {ts1 ts2 fs : List Expr} {e' : Expr} {σ' : State} :
    ((forkWPs (wp (M := M) s) ts1 ∗ forkWPs (wp s) ts2) ∗
      ((stInterp σ' ∗ wsat ∗ ownEn ⊤) ∗ (wp s ⊤ e' (fun _ => Trueₕ) ∗ forkWPs (wp s) fs))) ⊢
    ((stInterp σ' ∗ wsat ∗ ownEn ⊤) ∗ forkWPs (wp s) ((ts1 ++ e' :: ts2) ++ fs)) := by
  rw [forkWPs_append, forkWPs_pull]
  exact entails_of_eq (by sep_ac)

private theorem poolWP_focus {e0 e : Expr} {ts1 ts2 : List Expr} {Φ : Val → HPred M} :
    poolWP s (e0 :: ts1 ++ e :: ts2) Φ ⊢
      (wp s ⊤ e (fun _ => Trueₕ) ∗ (wp s ⊤ e0 Φ ∗ (forkWPs (wp s) ts1 ∗ forkWPs (wp s) ts2))) := by
  show (wp s ⊤ e0 Φ ∗ forkWPs (wp s) (ts1 ++ e :: ts2)) ⊢ _
  rw [forkWPs_pull ts1 ts2 e]
  exact entails_of_eq (by sep_ac)

theorem poolWP_step {T T' : List Expr} {σ σ' : State}
    {Φ : Val → HPred M} {k : Knot M} {m : ℕ}
    (hstep : PoolStep T σ T' σ')
    (hk : ((stInterp σ ∗ wsat ∗ ownEn ⊤) ∗ poolWP s T Φ) k) (hlev : k.level = m + 2) :
    ∃ k', k'.level = m + 1 ∧ ((stInterp σ' ∗ wsat ∗ ownEn ⊤) ∗ poolWP s T' Φ) k' := by
  cases hstep with
  | step ts1 ts2 hs =>
    rename_i e e' fs
    cases ts1 with
    | nil =>
      have E0 : ((stInterp σ ∗ wsat ∗ ownEn ⊤) ∗ (wp s ⊤ e Φ ∗ forkWPs (wp s) ts2)) ⊢
          (((stInterp σ ∗ wsat ∗ ownEn ⊤) ∗ wp s ⊤ e Φ) ∗ forkWPs (wp s) ts2) := sepConj_assoc_mpr
      obtain ⟨k', hlev', hProd⟩ :=
        wp_step_fork_frame (Φ := Φ) (R := forkWPs (wp s) ts2) hs (E0 k hk) hlev
      refine ⟨k', hlev', ?_⟩
      exact (entails_trans
        (show _ ⊢ (stInterp σ' ∗ wsat ∗ ownEn ⊤) ∗ (wp s ⊤ e' Φ ∗ (forkWPs (wp s) ts2 ∗ forkWPs (wp s) fs))
          from entails_of_eq (by sep_ac))
        (sepConj_mono entails_refl
          (sepConj_mono entails_refl (entails_of_eq (forkWPs_append ts2 fs).symm)))) k' hProd
    | cons e0 ts1' =>
      have E1 : ((stInterp σ ∗ wsat ∗ ownEn ⊤) ∗ poolWP s (e0 :: ts1' ++ e :: ts2) Φ) ⊢
          (((stInterp σ ∗ wsat ∗ ownEn ⊤) ∗ wp s ⊤ e (fun _ => Trueₕ)) ∗
            (wp s ⊤ e0 Φ ∗ (forkWPs (wp s) ts1' ∗ forkWPs (wp s) ts2))) :=
        (sepConj_mono entails_refl poolWP_focus).trans sepConj_assoc_mpr
      obtain ⟨k', hlev', hProd⟩ :=
        wp_step_fork_frame (Φ := fun _ => Trueₕ)
          (R := wp s ⊤ e0 Φ ∗ (forkWPs (wp s) ts1' ∗ forkWPs (wp s) ts2))
          hs (E1 k hk) hlev
      refine ⟨k', hlev', ?_⟩
      have hgoal : ((wp s ⊤ e0 Φ ∗ (forkWPs (wp s) ts1' ∗ forkWPs (wp s) ts2)) ∗
            ((stInterp σ' ∗ wsat ∗ ownEn ⊤) ∗ (wp s ⊤ e' (fun _ => Trueₕ) ∗ forkWPs (wp s) fs))) ⊢
          ((stInterp σ' ∗ wsat ∗ ownEn ⊤) ∗ poolWP s (e0 :: ts1' ++ e' :: ts2 ++ fs) Φ) := by
        grw [entails_of_eq (SepLogic.star_assoc _ _ _)]
        grw [sepStar_mono entails_refl (forkWPs_reassemble (ts1 := ts1'))]
        rw [List.append_assoc ts1' (e' :: ts2) fs]
        show _ ⊢ (stInterp σ' ∗ wsat ∗ ownEn ⊤) ∗ (wp s ⊤ e0 Φ ∗ forkWPs (wp s) (ts1' ++ e' :: ts2 ++ fs))
        exact entails_of_eq (by sep_ac)
      exact hgoal k' hProd

theorem poolWP_run {Φ : Val → HPred M} :
    ∀ {m : ℕ} {T : List Expr} {σ : State} {T' : List Expr} {σ' : State},
      PoolStepsN m T σ T' σ' → ∀ {k : Knot M}, m < k.level →
        ((stInterp σ ∗ wsat ∗ ownEn ⊤) ∗ poolWP s T Φ) k →
        ∃ k', k'.level = k.level - m ∧ ((stInterp σ' ∗ wsat ∗ ownEn ⊤) ∗ poolWP s T' Φ) k' := by
  intro m T σ T' σ' hsteps
  induction hsteps with
  | zero T σ => intro k _ hk; exact ⟨k, by omega, hk⟩
  | @succ m T σ T1 σ1 T' σ' hstep _ ih =>
    intro k hkm hk
    obtain ⟨k1, hlev1, hk1⟩ := poolWP_step hstep hk (m := k.level - 2) (by omega)
    obtain ⟨k', hlev', hk'⟩ := ih (k := k1) (by rw [hlev1]; omega) hk1
    exact ⟨k', by rw [hlev', hlev1]; omega, hk'⟩

private theorem wp_reducible {e : Expr} {σ : State} {Φ : Val → HPred M}
    {k : Knot M} (hpos : 1 ≤ k.level) (hnv : toVal e = none)
    (hk : ((stInterp σ ∗ wsat ∗ ownEn ⊤) ∗ wp true ⊤ e Φ) k) : reducible e σ := by
  have hBody : ((stInterp σ ∗ wsat ∗ ownEn ⊤) ∗ wp true ⊤ e Φ) ⊢
      bupd0 (prop (true = false ∨ reducible e σ) ∨ₕ ▷ Falseₕ) :=
    (wp_nonval_elim hnv).trans (bupd0_mono HPred.and_elim_l)
  obtain ⟨k', hlev', hOr⟩ := bupd0_extract_level (hBody k hk) (by omega)
  cases hOr with
  | inl h => exact h.resolve_left (by simp)
  | inr hl => exact absurd (later_false_iff.mp hl) (by rw [hlev']; omega)

theorem poolWP_safe_reducible {T : List Expr} {σ : State} {ei : Expr}
    {Φ : Val → HPred M} {k : Knot M} (hpos : 1 ≤ k.level) (hin : ei ∈ T)
    (hnv : toVal ei = none) (hk : ((stInterp σ ∗ wsat ∗ ownEn ⊤) ∗ poolWP true T Φ) k) :
    reducible ei σ := by
  obtain ⟨ts1, ts2, rfl⟩ := List.append_of_mem hin
  cases ts1 with
  | nil =>
    have hval := sepConj_mono_r (sep_weaken_r (Q := forkWPs (wp true) ts2)) k hk
    exact wp_reducible hpos hnv hval
  | cons e0 ts1' =>
    have hval := sepConj_mono_r sep_weaken_r k ((sepConj_mono entails_refl poolWP_focus) k hk)
    exact wp_reducible hpos hnv hval

/-- No thread is stuck -/
private theorem poolWP_run_single {e : Expr} {σ0 σ : State} {T : List Expr}
    {Φ : Val → HPred M} {Init : HPred M} {k : Knot M} {m : ℕ}
    (hk : ((stInterp σ0 ∗ wsat ∗ ownEn ⊤) ∗ Init) k)
    (hderiv : ((stInterp σ0 ∗ wsat ∗ ownEn ⊤) ∗ Init) ⊢
      bupd0 ((stInterp σ0 ∗ wsat ∗ ownEn ⊤) ∗ wp s ⊤ e Φ))
    (hsteps : PoolStepsN m [e] σ0 T σ) (hkl : m < k.level) :
    ∃ k', 1 ≤ k'.level ∧ ((stInterp σ ∗ wsat ∗ ownEn ⊤) ∗ poolWP s T Φ) k' := by
  obtain ⟨k1, hlev1, hk1⟩ := bupd0_extract_level (hderiv k hk) (by omega)
  obtain ⟨k', hlev', hk'⟩ := poolWP_run hsteps (by rw [hlev1]; exact hkl)
    ((sepConj_mono entails_refl sepConj_emp_r_mpr) k1 hk1)
  exact ⟨k', by rw [hlev', hlev1]; omega, hk'⟩

theorem pool_adequacy_post {e : Expr} {σ0 : State} {T : List Expr} {σ : State} {v : Val}
    {rest : List Expr} {φ : Val → Prop} {Init : HPred M}
    {k : Knot M} {m : ℕ}
    (hk : ((stInterp σ0 ∗ wsat ∗ ownEn ⊤) ∗ Init) k)
    (hderiv : ((stInterp σ0 ∗ wsat ∗ ownEn ⊤) ∗ Init) ⊢
      bupd0 ((stInterp σ0 ∗ wsat ∗ ownEn ⊤) ∗ wp s ⊤ e (fun w => prop (φ w))))
    (hsteps : PoolStepsN m [e] σ0 T σ) (hkl : m < k.level) (hT : T = ofVal (Expr := Expr) v :: rest) : φ v := by
  obtain ⟨k', hpos, hk'⟩ := poolWP_run_single hk hderiv hsteps hkl
  rw [hT] at hk'
  have hval := sepConj_mono_r sep_weaken_r k' hk'
  obtain ⟨k3, _, hpost⟩ := bupd0_extract_level (wp_val_elim k' hval) (by omega)
  exact sep_weaken_l _ hpost

theorem pool_adequacy_safe {e : Expr} {σ0 : State} {T : List Expr} {σ : State} {ei : Expr}
    {φ : Val → Prop} {Init : HPred M} {k : Knot M} {m : ℕ}
    (hk : ((stInterp σ0 ∗ wsat ∗ ownEn ⊤) ∗ Init) k)
    (hderiv : ((stInterp σ0 ∗ wsat ∗ ownEn ⊤) ∗ Init) ⊢
      bupd0 ((stInterp σ0 ∗ wsat ∗ ownEn ⊤) ∗ wp true ⊤ e (fun w => prop (φ w))))
    (hsteps : PoolStepsN m [e] σ0 T σ) (hkl : m < k.level) (hin : ei ∈ T) :
    (∃ v, ei = ofVal (Expr := Expr) v) ∨ reducible ei σ := by
  obtain ⟨k', hpos, hk'⟩ := poolWP_run_single hk hderiv hsteps hkl
  by_cases hval : ∃ v, ei = ofVal (Expr := Expr) v
  · exact Or.inl hval
  · right
    exact poolWP_safe_reducible hpos hin
      (nonval_iff.mpr (fun w hw => hval ⟨w, hw⟩)) hk'

end Adequacy

end Indirection

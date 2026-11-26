module

public import Indirection.ProgramLogic.Logic.Fupd
public import Indirection.Base.Rec
public import Indirection.ProgramLogic.Language

@[expose] public section

open scoped SepLogic

namespace Indirection

/-- The state interpretation: an assertion relating concrete state to logical state -/
class StateInterp (State : Type) (M : Type → Type)
    [∀ P, RA (M P)] [RAFunctor M] where
  stInterp : State → HPred M

export StateInterp (stInterp)

open Language

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]
  {Expr Val State Ctx : Type} [Language Expr Val State Ctx] {E E1 E2 : Mask} {s : Bool}

/-! # The weakest precondition -/

/-- Separating conjunction of WPs of a list of threads, which all have trivial postconditions -/
def forkWPs (W : Mask → Expr → (Val → HPred M) → HPred M) (T : List Expr) : HPred M :=
  sepAll (T.map (fun e => W ⊤ e (fun _ => Trueₕ)))

theorem forkWPs_nil {W : Mask → Expr → (Val → HPred M) → HPred M} :
    forkWPs W [] = emp := rfl

theorem forkWPs_cons {W : Mask → Expr → (Val → HPred M) → HPred M} (e : Expr) (T : List Expr) :
    forkWPs W (e :: T) = (W ⊤ e (fun _ => Trueₕ) ∗ forkWPs W T) := rfl

theorem forkWPs_mono {W1 W2 : Mask → Expr → (Val → HPred M) → HPred M}
    (h : ∀ e, W1 ⊤ e (fun _ => Trueₕ) ⊢ W2 ⊤ e (fun _ => Trueₕ)) (T : List Expr) :
    forkWPs W1 T ⊢ forkWPs W2 T := by
  induction T with
  | nil => exact entails_refl
  | cons e T ih =>
    rw [forkWPs_cons, forkWPs_cons]
    exact sepConj_mono (h e) ih

/-- The preservation half of the wp step case -/
def stepPreserve (e : Expr) (σ : State) (K : Expr → State → List Expr → HPred M) : HPred M :=
  ∀ₕ e' σ' fs. ((prop (step e σ e' σ' fs)) →ₕ |==> (▷ (bupd0 (K e' σ' fs))))

theorem stepPreserve_mono {e : Expr} {σ : State} {K1 K2 : Expr → State → List Expr → HPred M}
    (h : ∀ e' σ' fs, step e σ e' σ' fs → K1 e' σ' fs ⊢ bupd0 (K2 e' σ' fs)) :
    stepPreserve e σ K1 ⊢ stepPreserve e σ K2 := by
  unfold stepPreserve
  apply HPred.all_mono; intro e'
  apply HPred.all_mono; intro σ'
  apply HPred.all_mono; intro fs
  refine (fun _ hk k' hnec hstep => (?_ : _ ⊢ _) k' (hk k' hnec hstep))
  apply bupd_mono; apply HPred.later_mono
  exact (bupd0_mono (h e' σ' fs hstep)).trans bupd0_trans

theorem stepPreserve_frame {e : Expr} {σ : State} {K : Expr → State → List Expr → HPred M}
    {R : HPred M} :
    ((▷ R) ∗ stepPreserve e σ K) ⊢ stepPreserve e σ (fun e' σ' fs => R ∗ K e' σ' fs) := by
  unfold stepPreserve
  grw [sepStar_all_l]
  apply HPred.all_mono; intro e'
  grw [sepStar_all_l]
  apply HPred.all_mono; intro σ'
  grw [sepStar_all_l]
  apply HPred.all_mono; intro fs
  grw [sepStar_impl_frame_pure]
  apply HPred.impl_mono_r
  grw [sepStar_bupd_frame_l]
  apply bupd_mono
  grw [later_sepStar_mpr]
  apply HPred.later_mono
  exact bupd0_frame

theorem stepPreserve_fill {e : Expr} {σ : State} {F : Ctx}
    {K : Expr → State → List Expr → HPred M} :
    stepPreserve (fill F e) σ K ⊢ stepPreserve e σ (fun e' σ' fs => K (fill F e') σ' fs) := by
  unfold stepPreserve
  apply HPred.all_intro; intro e'
  apply HPred.all_intro; intro σ'
  apply HPred.all_intro; intro fs
  refine (HPred.all_elim (fill F e')).trans
    ((HPred.all_elim σ').trans ((HPred.all_elim fs).trans ?_))
  exact fun _ hk k' hnec hstep => hk k' hnec (fill_step F hstep)

variable [StateInterp State M]

theorem stInterp_later_reducible {e : Expr} {P0 : HPred M}
    (hred : ∀ (σ : State) (k : Knot M), (stInterp σ ∗ P0) k → reducible e σ)
    {σ : State} {k : Knot M} (h : (stInterp σ ∗ ▷ P0) k) :
    (prop (reducible e σ) ∨ₕ ▷ Falseₕ) k := by
  by_cases hlev : k.level = 0
  · exact Or.inr (later_false_iff.mpr hlev)
  · left
    obtain ⟨⟨kn, kφ⟩, hvk⟩ := k
    have hkn : kn ≠ 0 := hlev
    obtain ⟨m, rfl⟩ : ∃ m, kn = m + 1 := ⟨kn - 1, by omega⟩
    have hlater : (▷ (stInterp σ ∗ P0)) (Knot.mk' kφ hvk) :=
      later_sepConj_mpr _ ((sepConj_mono HPred.later_intro entails_refl) _ h)
    exact hred σ _ (hlater _ (Plus.single (age_succ kφ hvk)))

variable [InG M InvF] [InG M RegF] [InG M MaskF]

def stepPost (W : Mask → Expr → (Val → HPred M) → HPred M) (E : Mask) (Φ : Val → HPred M)
    (e : Expr) (σ : State) (fs : List Expr) : HPred M :=
  (stInterp σ ∗ wsat ∗ ownEn E) ∗ W E e Φ ∗ forkWPs W fs

/-- The pre-wp contractive functor.

* `s`: the stuckness mode. When `true`, a non-value `e` must be reducible. When `false`, it may be stuck.
* `W`: recursive occurrence
* `E`: the mask of invariants that are currently enabled/openable
* `e`: program
* `Φ`: postcondition -/
def wpPre (s : Bool) (W : Mask → Expr → (Val → HPred M) → HPred M)
    (E : Mask) (e : Expr) (Φ : Val → HPred M) : HPred M :=
  ∀ₕ σ. (stInterp σ ∗ wsat ∗ ownEn E) -∗ bupd0 (match toVal e with
    | some v => (stInterp σ ∗ wsat ∗ ownEn E) ∗ Φ v
    | none =>
        ((prop (s = false ∨ reducible e σ)) ∨ₕ ▷ Falseₕ) ∧ₕ stepPreserve e σ (stepPost W E Φ))

def wpF (s : Bool) :
    (Mask × Expr × (Val → HPred M) → HPred M) →
      (Mask × Expr × (Val → HPred M) → HPred M) :=
  fun W p => wpPre s (fun E e Φ => W (E, e, Φ)) p.1 p.2.1 p.2.2

theorem wpF_contractive (s : Bool) : Contractive (wpF (M := M) (Expr := Expr) s) := by
  intro P Q k hPQ ⟨E, e, Φ⟩
  show wpPre s (fun E e Φ => P (E, e, Φ)) E e Φ k ↔ wpPre s (fun E e Φ => Q (E, e, Φ)) E e Φ k
  refine agreeAt_all (fun σ => agreeAt_wand agreeAt_refl (agreeAt_bupd0 ?_)) k (le_refl _)
  cases toVal e with
  | some v => exact agreeAt_refl
  | none =>
    exact agreeAt_and agreeAt_refl (agreeAt_all fun e' => agreeAt_all fun σ' => agreeAt_all fun fs =>
      agreeAt_impl agreeAt_refl (agreeAt_bupd (agreeAt_later fun k' hk' =>
        agreeAt_bupd0 (agreeAt_sep agreeAt_refl (agreeAt_sep
          (agreeAt_of_agreeLt (hPQ (E, e', Φ)) hk')
          (agreeAt_sepAll
            (fun ef => agreeAt_of_agreeLt (hPQ (⊤, ef, fun _ => Trueₕ)) hk') fs)))
          k' (le_refl _))))

def wp (s : Bool) (E : Mask) (e : Expr)
    (Φ : Val → HPred M) : HPred M :=
  fixpoint (wpF s) (wpF_contractive s) (E, e, Φ)

namespace Wp

/-! ### Unfolding -/

/-- The fixed-point unfolding -/
theorem wp_unfold {e : Expr} {Φ : Val → HPred M} :
    wp s E e Φ = wpPre s (fun E e Φ => wp s E e Φ) E e Φ :=
  congrFun (fixpoint_unfold (wpF s) (wpF_contractive s)) (E, e, Φ)

theorem wp_unfold_val {v : Val} {Φ : Val → HPred M} :
    wp s E (ofVal (Expr := Expr) v) Φ
      = (∀ₕ σ. (stInterp (State := State) σ ∗ wsat ∗ ownEn E) -∗
          bupd0 ((stInterp σ ∗ wsat ∗ ownEn E) ∗ Φ v)) := by
  rw [wp_unfold]
  simp only [wpPre, toVal_ofVal]

theorem wp_unfold_nonval {e : Expr} {Φ : Val → HPred M}
    (hnv : toVal e = none) :
    wp s E e Φ =
      (∀ₕ σ. (stInterp σ ∗ wsat ∗ ownEn E) -∗ bupd0
        (((prop (s = false ∨ reducible e σ)) ∨ₕ ▷ Falseₕ) ∧ₕ
          stepPreserve e σ (stepPost (wp s) E Φ))) := by
  rw [wp_unfold]
  simp only [wpPre, hnv]

/-! ### Nonexpansiveness -/

/-- Nonexpansiveness in the postcondition -/
theorem wp_ne {E : Mask} {e : Expr} {Φ Ψ : Val → HPred M} {n : ℕ}
    (h : ∀ v, AgreeAt n (Φ v) (Ψ v)) :
    AgreeAt n (wp s E e Φ) (wp s E e Ψ) := by
  induction n using Nat.strong_induction_on generalizing Φ Ψ E e with
  | _ n ih =>
    intro k hk
    rw [wp_unfold, wp_unfold]
    refine agreeAt_all (fun σ => agreeAt_wand agreeAt_refl (agreeAt_bupd0 ?_)) k hk
    cases toVal e with
    | some v => exact agreeAt_sep agreeAt_refl (h v)
    | none =>
      exact agreeAt_and agreeAt_refl (agreeAt_all fun e' => agreeAt_all fun σ' => agreeAt_all fun fs =>
        agreeAt_impl agreeAt_refl (agreeAt_bupd (agreeAt_later fun k' hk' =>
          agreeAt_bupd0 (agreeAt_sep agreeAt_refl (agreeAt_sep
            (ih k'.val.1 hk' (fun v k2 hk2 => h v k2 (le_trans hk2 (le_of_lt hk'))))
            agreeAt_refl))
            k' (le_refl _))))

/-! ### Intro/elim -/

theorem wp_intro {e : Expr} {P : HPred M} {Φ : Val → HPred M}
    (h : ∀ σ, ((stInterp σ ∗ wsat ∗ ownEn E) ∗ P) ⊢ bupd0 (match toVal e with
      | some v => (stInterp σ ∗ wsat ∗ ownEn E) ∗ Φ v
      | none =>
          ((prop (s = false ∨ reducible e σ)) ∨ₕ ▷ Falseₕ) ∧ₕ
            stepPreserve e σ (stepPost (wp s) E Φ))) :
    P ⊢ wp s E e Φ := by
  rw [wp_unfold]
  apply HPred.all_intro; intro σ
  apply wand_intro_r
  exact sepConj_comm_mp.trans (h σ)

theorem wp_nonval_intro {e : Expr} {P : HPred M} {Φ : Val → HPred M}
    (hnv : toVal e = none)
    (h : ∀ σ, ((stInterp σ ∗ wsat ∗ ownEn E) ∗ P) ⊢ bupd0
      (((prop (s = false ∨ reducible e σ)) ∨ₕ ▷ Falseₕ) ∧ₕ
        stepPreserve e σ (stepPost (wp s) E Φ))) :
    P ⊢ wp s E e Φ := by
  rw [wp_unfold_nonval hnv]
  apply HPred.all_intro; intro σ
  apply wand_intro_r
  exact sepConj_comm_mp.trans (h σ)

theorem wp_val_elim {v : Val} {Φ : Val → HPred M} {σ : State} :
    ((stInterp σ ∗ wsat ∗ ownEn E) ∗ wp s E (ofVal (Expr := Expr) v) Φ) ⊢
      bupd0 ((stInterp σ ∗ wsat ∗ ownEn E) ∗ Φ v) := by
  rw [wp_unfold_val]
  exact (sepConj_mono entails_refl (HPred.all_elim σ)).trans wand_elim_r

theorem wp_nonval_elim {e : Expr} {Φ : Val → HPred M} (hnv : toVal e = none) {σ : State} :
    ((stInterp σ ∗ wsat ∗ ownEn E) ∗ wp s E e Φ) ⊢ bupd0
      (((prop (s = false ∨ reducible e σ)) ∨ₕ ▷ Falseₕ) ∧ₕ
        stepPreserve e σ (stepPost (wp s) E Φ)) := by
  rw [wp_unfold_nonval hnv]
  exact (sepConj_mono entails_refl (HPred.all_elim σ)).trans wand_elim_r

/-! ### Fixed-point induction -/

theorem wp_ind {e : Expr} {Φ Ψ : Val → HPred M}
    (h : ∀ W : Mask → Expr → (Val → HPred M) → HPred M,
      (∀ e, W E1 e Φ ⊢ W E2 e Ψ) → ∀ e, wpPre s W E1 e Φ ⊢ wpPre s W E2 e Ψ) :
    wp s E1 e Φ ⊢ wp s E2 e Ψ :=
  fixpoint_ind (wpF_contractive s)
    (fun W e' => W (E1, e', Φ)) (fun W e' => W (E2, e', Ψ))
    (fun _ _ y k hag hk => (hag (E1, y, Φ) k (le_refl _)).mp hk)
    (fun _ _ y k hag hk => (hag (E2, y, Ψ) k (le_refl _)).mp hk)
    (fun _ => entails_refl)
    (fun W hS y => h (fun E' e' Φ' => W (E', e', Φ')) hS y)
    e

/-! ### Value, monotonicity, framing and fancy update -/

@[gcongr]
theorem wp_mono {e : Expr} {Φ Ψ : Val → HPred M} (h : ∀ v, Φ v ⊢ Ψ v) :
    wp s E e Φ ⊢ wp s E e Ψ := by
  apply wp_ind; intro W hW e
  apply HPred.all_mono; intro σ
  apply wand_mono entails_refl; apply bupd0_mono
  cases hv : toVal e with
  | some v => exact sepConj_mono entails_refl (h v)
  | none =>
    apply HPred.and_mono_r
    exact stepPreserve_mono fun e' σ' fs _ =>
      (sepConj_mono entails_refl (sepConj_mono (hW e') entails_refl)).trans bupd0_intro

theorem wp_frame {e : Expr} {Q : HPred M} {Φ : Val → HPred M} :
    (Q ∗ wp s E e Φ) ⊢ wp s E e (fun v => Q ∗ Φ v) := by
  have pre : ∀ {W : Mask → Expr → (Val → HPred M) → HPred M},
      (∀ e' : Expr, (Q ∗ W E e' Φ) ⊢ W E e' (fun v => Q ∗ Φ v)) → ∀ {e : Expr},
        (Q ∗ wpPre s W E e Φ) ⊢ wpPre s W E e (fun v => Q ∗ Φ v) := by
    intro W hW e
    unfold wpPre
    grw [sepStar_all_l]
    apply HPred.all_mono; intro σ
    grw [sepStar_wand_l]
    apply wand_mono entails_refl
    grw [bupd0_frame]
    apply bupd0_mono
    cases hv : toVal e with
    | some v => exact (entails_of_eq (by sep_ac))
    | none =>
      grw [sepStar_or_later_frame]
      apply HPred.and_mono_r
      refine (sepConj_mono HPred.later_intro entails_refl).trans
        (stepPreserve_frame.trans (stepPreserve_mono fun e' σ' fs _ => ?_))
      simp only [stepPost]
      grw [← bupd0_intro]
      sl_perm (stInterp σ' ∗ wsat ∗ ownEn E) ∗ ((Q ∗ W E e' Φ) ∗ forkWPs W fs)
      exact sepConj_mono entails_refl (sepConj_mono (hW e') entails_refl)
  refine fixpoint_ind (wpF_contractive s)
    (fun W e' => Q ∗ W (E, e', Φ)) (fun W e' => W (E, e', fun v => Q ∗ Φ v))
    ?_ (fun W1 W2 y k hag hk => (hag (E, y, fun v => Q ∗ Φ v) k (le_refl _)).mp hk)
    ?_ (fun W hS y => pre (W := fun E' e' Φ' => W (E', e', Φ')) hS)
    e
  · rintro W1 W2 y k hag ⟨h1, h2, hj, hQ, hw⟩
    exact ⟨h1, h2, hj, hQ, (hag (E, y, Φ) h2 (le_of_eq hj.level_right)).mp hw⟩
  · rintro y k ⟨h1, h2, hj, hQ, hF⟩
    exact hF.elim

theorem wp_val {v : Val} {Φ : Val → HPred M} : Φ v ⊢ wp s E (ofVal (Expr := Expr) v) Φ := by
  apply wp_intro; intro σ
  simp only [toVal_ofVal]
  exact bupd0_intro

theorem fupd_wp {e : Expr} {Φ : Val → HPred M} :
    (|={E}=> (wp s E e Φ)) ⊢ wp s E e Φ := by
  apply wp_intro; intro σ
  refine fupd_wand_frame.trans ((bupd0_mono ?_).trans bupd0_trans)
  rw [wp_unfold]
  exact (sepConj_mono entails_refl (HPred.all_elim σ)).trans wand_elim_r

theorem wp_val_fupd {v : Val} {Φ : Val → HPred M} :
    (|={E}=> (Φ v)) ⊢ wp s E (ofVal (Expr := Expr) v) Φ :=
  (fupd_mono wp_val).trans fupd_wp

theorem bupd_wp {e : Expr} {Φ : Val → HPred M} :
    (|==> (wp s E e Φ)) ⊢ wp s E e Φ :=
  bupd_fupd.trans fupd_wp

theorem wp_fupd {e : Expr} {Φ : Val → HPred M} :
    wp s E e (fun v => |={E}=> (Φ v)) ⊢ wp s E e Φ := by
  apply wp_ind; intro W hW e
  apply HPred.all_mono; intro σ
  apply wand_mono entails_refl
  cases hv : toVal e with
  | some v => exact (bupd0_mono fupd_wand_frame).trans bupd0_trans
  | none =>
    apply bupd0_mono
    apply HPred.and_mono_r
    exact stepPreserve_mono fun e' σ' fs _ =>
      (sepConj_mono entails_refl (sepConj_mono (hW e') entails_refl)).trans bupd0_intro

theorem wp_mask_mono {e : Expr} {Φ : Val → HPred M} (h : ∀ ι, ι ∈ E1 → ι ∈ E2) :
    wp s E1 e Φ ⊢ wp s E2 e Φ := by
  have hd : Mask.Disj E1 (E2 \ E1) := Mask.disj_sdiff_self E1 E2
  have hE : E1 ∪ (E2 \ E1) = E2 := Mask.union_sdiff_of_subset h
  have hsplit : ownEn (M := M) E2 ⊢ (ownEn E1 ∗ ownEn (E2 \ E1)) := by
    have h1 := ownMask_split (M := M) (γ := γen) hd
    rwa [hE] at h1
  have hcomb : (ownEn (M := M) E1 ∗ ownEn (E2 \ E1)) ⊢ ownEn E2 := by
    have h1 := ownMask_combine (M := M) (γ := γen) hd
    rwa [hE] at h1
  have hs : ∀ σ : State, ((stInterp σ : HPred M) ∗ wsat ∗ ownEn E2) ⊢
      (ownEn (E2 \ E1) ∗ (stInterp σ ∗ wsat ∗ ownEn E1)) := by
    intro σ
    exact (sepConj_mono entails_refl (sepConj_mono entails_refl hsplit)).trans
      (entails_of_eq (by sep_ac))
  have hc : ∀ σ : State, (ownEn (E2 \ E1) ∗ ((stInterp σ : HPred M) ∗ wsat ∗ ownEn E1)) ⊢
      (stInterp σ ∗ wsat ∗ ownEn E2) := by
    intro σ
    exact entails_trans (entails_of_eq (by sep_ac))
      (sepConj_mono entails_refl (sepConj_mono entails_refl hcomb))
  apply wp_ind; intro W hW e
  apply HPred.all_mono; intro σ
  apply wand_intro_r
  refine (sepConj_mono entails_refl (hs σ)).trans ?_
  refine sepConj_comm_mp.trans (sepConj_assoc_mp.trans ?_)
  refine (sepConj_mono entails_refl wand_elim_r).trans ?_
  refine bupd0_frame.trans (bupd0_mono ?_)
  cases hv : toVal e with
  | some v => exact sepConj_assoc_mpr.trans (sepConj_mono (hc σ) entails_refl)
  | none =>
    grw [sepStar_or_later_frame]
    apply HPred.and_mono_r
    refine (sepConj_mono HPred.later_intro entails_refl).trans
      (stepPreserve_frame.trans (stepPreserve_mono fun e' σ' fs _ => ?_))
    simp only [stepPost]
    grw [← bupd0_intro]
    exact sepConj_assoc_mpr.trans (sepConj_mono (hc σ') (sepConj_mono (hW e') entails_refl))

theorem wp_stuck_weaken {e : Expr} {Φ : Val → HPred M} :
    wp true E e Φ ⊢ wp false E e Φ := by
  refine fixpoint_mono (wpF_contractive true) (wpF_contractive false) ?_ (E, e, Φ)
  rintro W1 W2 hW ⟨E, e, Φ⟩
  show wpPre true (fun E e Φ => W1 (E, e, Φ)) E e Φ ⊢
    wpPre false (fun E e Φ => W2 (E, e, Φ)) E e Φ
  apply HPred.all_mono; intro σ
  apply wand_mono entails_refl; apply bupd0_mono
  cases hv : toVal e with
  | some v => exact entails_refl
  | none =>
    apply HPred.and_mono
    · apply HPred.or_mono_l
      exact fun _ _ => Or.inl rfl
    · exact stepPreserve_mono fun e' σ' fs _ =>
        (sepConj_mono entails_refl (sepConj_mono (hW (E, e', Φ))
          (forkWPs_mono (fun ef => hW (⊤, ef, fun _ => Trueₕ)) fs))).trans bupd0_intro

theorem wp_strong_mono {s1 s2 : Bool} {e : Expr} {Φ Ψ : Val → HPred M}
    (hs : s1 = false → s2 = false)
    (hE : ∀ ι, ι ∈ E1 → ι ∈ E2) :
    ((∀ₕ v. (Φ v -∗ |={E2}=> (Ψ v))) ∗ wp s1 E1 e Φ) ⊢ wp s2 E2 e Ψ := by
  have hstuck : ∀ {Φ1 : Val → HPred M}, wp s1 E2 e Φ1 ⊢ wp s2 E2 e Φ1 := by
    intro Φ1
    cases s1 <;> cases s2
    · exact entails_refl
    · exact absurd (hs rfl) (by simp)
    · exact wp_stuck_weaken
    · exact entails_refl
  refine wp_frame.trans ((wp_mask_mono hE).trans (hstuck.trans
    ((wp_mono fun v => ?_).trans wp_fupd)))
  exact (sepConj_mono (HPred.all_elim v) entails_refl).trans wand_elim_l

/-! ### Step rules -/

/-- Raw step rule -/
theorem wp_lift_step {e : Expr} {A : HPred M} {Φ : Val → HPred M}
    (hnv : toVal e = none)
    (hred : ∀ (σ : State) (k : Knot M), (stInterp σ ∗ A) k → reducible e σ)
    (hbody : ∀ (σ σ' : State) (e' : Expr) (fs : List Expr), step e σ e' σ' fs →
      (stInterp σ ∗ A) ⊢ |==> ((stInterp σ' ∗ wp s E e' Φ) ∗ forkWPs (wp s) fs)) :
    (▷ A) ⊢ wp s E e Φ := by
  apply wp_nonval_intro hnv; intro σ
  grw [← bupd0_intro]
  intro k hk
  refine ⟨?_, ?_⟩
  · cases stInterp_later_reducible hred ((sepConj_mono sep_weaken_r entails_refl) k hk) with
    | inl hr => exact Or.inl (Or.inr hr)
    | inr hl => exact Or.inr hl
  · intro e' σ' fs k'' hnec hstep
    have hplumb : ((stInterp σ ∗ wsat ∗ ownEn E) ∗ (▷ A)) ⊢
        |==> (▷ (bupd0 (stepPost (wp s) E Φ e' σ' fs))) := by
      grw [← bupd_intro]
      grw [sepStar_mono HPred.later_intro entails_refl]
      grw [later_sepStar_mpr]
      apply HPred.later_mono
      sl_perm (wsat ∗ ownEn E) ∗ (stInterp σ ∗ A)
      grw [sepStar_mono entails_refl (entails_trans (hbody σ σ' e' fs hstep) bupd0_of_bupd)]
      grw [bupd0_frame]
      exact bupd0_mono (entails_of_eq (by simp only [stepPost]; sep_ac))
    exact hplumb k'' (hpred_mono _ hnec hk)

theorem wp_step_fupd {e : Expr} {Q : HPred M} {Φ : Val → HPred M}
    (hnv : toVal e = none) (h : ∀ ι, ι ∈ E2 → ι ∈ E1) :
    ((|={E1,E2}=> (▷ (|={E2,E1}=> Q))) ∗ wp s E2 e Φ) ⊢ wp s E1 e (fun v => Q ∗ Φ v) := by
  apply wp_nonval_intro hnv; intro σ
  sl_perm ((stInterp σ ∗ wsat ∗ ownEn E1) ∗ (|={E1,E2}=> (▷ (|={E2,E1}=> Q)))) ∗ wp s E2 e Φ
  refine (sepConj_mono fupd_wand_frame entails_refl).trans ?_
  refine sepConj_comm_mp.trans (bupd0_frame.trans ((bupd0_mono ?_).trans bupd0_trans))
  sl_perm (▷ (|={E2,E1}=> Q)) ∗ ((stInterp σ ∗ wsat ∗ ownEn E2) ∗ wp s E2 e Φ)
  refine (sepConj_mono entails_refl (wp_nonval_elim hnv)).trans ?_
  refine bupd0_frame.trans (bupd0_mono ?_)
  grw [sepStar_or_later_frame]
  apply HPred.and_mono_r
  refine stepPreserve_frame.trans (stepPreserve_mono fun e' σ' fs _ => ?_)
  simp only [stepPost]
  sl_perm ((stInterp σ' ∗ wsat ∗ ownEn E2) ∗ (|={E2,E1}=> Q)) ∗
    (wp s E2 e' Φ ∗ forkWPs (wp s) fs)
  refine (sepConj_mono fupd_wand_frame entails_refl).trans ?_
  refine sepConj_comm_mp.trans (bupd0_frame.trans (bupd0_mono ?_))
  sl_perm (stInterp σ' ∗ wsat ∗ ownEn E1) ∗ ((Q ∗ wp s E2 e' Φ) ∗ forkWPs (wp s) fs)
  exact sepConj_mono entails_refl (sepConj_mono
    ((sepConj_mono entails_refl (wp_mask_mono h)).trans wp_frame) entails_refl)

theorem wp_frame_step {e : Expr} {Q : HPred M} {Φ : Val → HPred M}
    (hnv : toVal e = none) :
    ((▷ Q) ∗ wp s E e Φ) ⊢ wp s E e (fun v => Q ∗ Φ v) :=
  (sepConj_mono ((HPred.later_mono fupd_intro).trans fupd_intro) entails_refl).trans
    (wp_step_fupd hnv (fun _ h => h))

theorem wp_stuck {e : Expr} {Φ : Val → HPred M}
    (hnv : toVal e = none)
    (hstuck : ∀ (σ σ' : State) (e' : Expr) (fs : List Expr), ¬ step e σ e' σ' fs) :
    (Trueₕ : HPred M) ⊢ wp false E e Φ := by
  apply wp_nonval_intro hnv; intro σ
  grw [← bupd0_intro]
  intro k _
  exact ⟨Or.inl (Or.inl rfl),
    fun e' σ' fs _ _ hstep => absurd hstep (hstuck σ σ' e' fs)⟩

/-! ### Pure reduction rules -/

theorem wp_pure_frame_later {e e0 : Expr} {P Q : HPred M} {Φ : Val → HPred M}
    (hnv : toVal e = none)
    (hred : ∀ σ, step e σ e0 σ [])
    (hdet : ∀ σ e' σ' fs, step e σ e' σ' fs → e' = e0 ∧ σ' = σ ∧ fs = [])
    (h : (Q ∗ P) ⊢ wp s E e0 Φ) :
    ((▷ Q) ∗ P) ⊢ wp s E e Φ := by
  grw [← wp_lift_step (A := Q ∗ P) hnv (fun σ _ _ => ⟨e0, σ, [], hred σ⟩) ?_]
  · grw [sepStar_mono entails_refl HPred.later_intro]
    exact later_sepConj_mpr
  intro σ σ' e' fs hstep
  obtain ⟨rfl, rfl, rfl⟩ := hdet σ e' σ' fs hstep
  simp only [forkWPs_nil]
  exact entails_trans (sepConj_mono entails_refl h)
    (entails_trans (sepConj_emp_r_mpr) bupd_intro)

theorem wp_pure {e e0 : Expr} {Φ : Val → HPred M}
    (hnv : toVal e = none)
    (hred : ∀ σ, step e σ e0 σ [])
    (hdet : ∀ σ e' σ' fs, step e σ e' σ' fs → e' = e0 ∧ σ' = σ ∧ fs = []) :
    wp s E e0 Φ ⊢ wp s E e Φ := by
  grw [← wp_lift_step (A := wp s E e0 Φ) hnv (fun σ _ _ => ⟨e0, σ, [], hred σ⟩) ?_]
  · exact HPred.later_intro
  intro σ σ' e' fs hstep
  obtain ⟨rfl, rfl, rfl⟩ := hdet σ e' σ' fs hstep
  simp only [forkWPs_nil]
  exact entails_trans (sepConj_emp_r_mpr) bupd_intro

theorem wp_pure_redex [Inhabited State] {e e0 : Expr} [PureCtx e e0] {Φ : Val → HPred M} :
    wp s E e0 Φ ⊢ wp s E e Φ :=
  wp_pure (PureCtx.nonval e e0) PureCtx.step PureCtx.det

theorem wp_pure_redex_later [Inhabited State] {e e0 : Expr} [PureCtx e e0] {P Q : HPred M}
    {Φ : Val → HPred M}
    (h : (Q ∗ P) ⊢ wp s E e0 Φ) :
    ((▷ Q) ∗ P) ⊢ wp s E e Φ :=
  wp_pure_frame_later (PureCtx.nonval e e0) PureCtx.step PureCtx.det h

/-! ### Bind -/

theorem wp_bind_gen {e : Expr} {K : Expr → Expr} {Φ : Val → HPred M}
    (hbase : ∀ v : Val,
      wp s E (ofVal (Expr := Expr) v) (fun w => wp s E (K (ofVal (Expr := Expr) w)) Φ) ⊢
        wp s E (K (ofVal (Expr := Expr) v)) Φ)
    (hnv : ∀ e1 : Expr, toVal e1 = none → toVal (K e1) = none)
    (hstep : ∀ (e1 : Expr) (σ1 : State) (e2 : Expr) (σ2 : State) (fs : List Expr),
      step e1 σ1 e2 σ2 fs → step (K e1) σ1 (K e2) σ2 fs)
    (hinv : ∀ (e1 : Expr) (σ1 : State) (e3 : Expr) (σ2 : State) (fs : List Expr),
      toVal e1 = none → step (K e1) σ1 e3 σ2 fs →
        ∃ e2, e3 = K e2 ∧ step e1 σ1 e2 σ2 fs) :
    wp s E e (fun v => wp s E (K (ofVal (Expr := Expr) v)) Φ) ⊢ wp s E (K e) Φ := by
  have key : ∀ (N : ℕ) (e : Expr) (k : Knot M), k.level = N →
      wp s E e (fun v => wp s E (K (ofVal (Expr := Expr) v)) Φ) k →
        wp s E (K e) Φ k := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro e k hN hk
      by_cases hval : ∃ v, e = ofVal (Expr := Expr) v
      · obtain ⟨v, rfl⟩ := hval
        exact hbase v k hk
      · have hnv1 : toVal e = none := nonval_iff.mpr (fun w hw => hval ⟨w, hw⟩)
        rw [wp_unfold_nonval hnv1] at hk
        rw [wp_unfold_nonval (hnv e hnv1)]
        unfold stepPreserve stepPost at hk ⊢
        intro σ
        apply wand.intro
        intro k1 hnec1 h1 hvw hSI k2 hnec2 kf2 kt2 hj2
        obtain ⟨k3, kt3, hj3, hM⟩ :=
          wand.elim (hk σ) hnec1 hvw hSI k2 hnec2 kf2 kt2 hj2
        refine ⟨k3, kt3, hj3, ?_⟩
        rcases hM with hl | ⟨hred, htail⟩
        · exact Or.inl hl
        refine Or.inr ⟨?_, ?_⟩
        · cases hred with
          | inl hr =>
            refine Or.inl (hr.imp id ?_)
            rintro ⟨e', σ', fs, hs⟩
            exact ⟨K e', σ', fs, hstep _ _ _ _ _ hs⟩
          | inr hl => exact Or.inr hl
        · intro e'' σ'' fs kc hnec_c hstep2 kd hnec_d kfd ktd hjd
          obtain ⟨e', rfl, hstep_e⟩ := hinv e σ e'' σ'' fs hnv1 hstep2
          obtain ⟨kd2, ktd2, hjd2, hlater⟩ :=
            htail e' σ'' fs kc hnec_c hstep_e kd hnec_d kfd ktd hjd
          refine ⟨kd2, ktd2, hjd2, ?_⟩
          intro ke hlaterE kf hnec_f kff ktf hjf
          obtain ⟨kf3, ktf3, hjf3, hrest⟩ :=
            hlater ke hlaterE kf hnec_f kff ktf hjf
          refine ⟨kf3, ktf3, hjf3, ?_⟩
          rcases hrest with hl | hrest
          · exact Or.inl hl
          refine Or.inr ?_
          have hkf : kf3.level < N := by
            have l1 : k1.level ≤ k.level := necR_level hnec1
            have l2 : k2.level ≤ k1.level := by simpa using necR_level hnec2
            have l2' : k3.level = k2.level := hj2.level_frame hj3
            have l3 : kc.level ≤ k3.level := necR_ext_level hnec_c
            have l4 : kd.level ≤ kc.level := necR_level hnec_d
            have l4' : kd2.level = kd.level := hjd.level_frame hjd2
            have l5 : ke.level < kd2.level := laterR_level hlaterE
            have l6 : kf.level ≤ ke.level := necR_level hnec_f
            have l6' : kf3.level = kf.level := hjf.level_frame hjf3
            omega
          obtain ⟨x₁, x₂, heq, hp, y₁, y₂, heq2, hy1, hy2⟩ := hrest
          exact ⟨x₁, x₂, heq, hp, y₁, y₂, heq2,
            ih _ hkf e' _ (heq2.level_left.trans heq.level_right) hy1, hy2⟩
  intro k hk
  exact key k.level e k rfl hk

/-- The general bind rule (`wp_bind` is specialised to let) -/
theorem wp_bind_ctx {e : Expr} {F : Ctx} {Φ : Val → HPred M} :
    wp s E e (fun v => wp s E (fill F (ofVal (Expr := Expr) v)) Φ) ⊢ wp s E (fill F e) Φ := by
  refine wp_bind_gen (K := fun e1 => fill F e1) ?_ (fun e1 _ => fill_nonval F e1)
    (fun _ _ _ _ _ hs => fill_step F hs)
    (fun e1 _ _ _ _ h1 h2 => fill_step_inv F h1 h2)
  intro v
  have hnv : toVal (fill F (ofVal (Expr := Expr) v)) = none := fill_nonval F _
  apply wp_nonval_intro hnv; intro σ
  exact wp_val_elim.trans ((bupd0_mono (wp_nonval_elim hnv)).trans bupd0_trans)

theorem wp_bind_ctxs {e : Expr} {K : Ctx} {Ks : List Ctx} {Φ : Val → HPred M} :
    wp s E e (fun v => wp s E (fills (K :: Ks) (ofVal (Expr := Expr) v)) Φ) ⊢
      wp s E (fills (K :: Ks) e) Φ := by
  refine wp_bind_gen (K := fun e1 => fills (K :: Ks) e1) ?_ (fun e1 _ => fill_nonval K _)
    (fun _ _ _ _ _ hs => fills_step _ hs)
    (fun e1 _ _ _ _ h1 h2 => fills_step_inv _ h1 h2)
  intro v
  have hnv : toVal (fills (K :: Ks) (ofVal (Expr := Expr) v)) = none := fill_nonval K _
  apply wp_nonval_intro hnv; intro σ
  exact wp_val_elim.trans ((bupd0_mono (wp_nonval_elim hnv)).trans bupd0_trans)

/-! ### Atomic expressions -/

/-- Mask-changing rule for atomic expressions -/
theorem wp_atomic {e : Expr} [inst : Atomic e] {Φ : Val → HPred M} :
    (|={E1,E2}=> (wp s E2 e (fun v => |={E2,E1}=> (Φ v)))) ⊢ wp s E1 e Φ := by
  apply wp_nonval_intro inst.nonval; intro σ
  refine fupd_wand_frame.trans ((bupd0_mono ?_).trans bupd0_trans)
  refine (wp_nonval_elim inst.nonval).trans (bupd0_mono (HPred.and_mono_r ?_))
  apply stepPreserve_mono; intro e' σ' fs hstep
  obtain ⟨rfl, hv'⟩ := inst.toval hstep
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hv'
  obtain rfl : ofVal (Expr := Expr) v = e' := ofVal_toVal hv
  simp only [stepPost, forkWPs_nil]
  grw [sepStar_mono entails_refl (entails_of_eq (SepLogic.star_emp_r _))]
  refine wp_val_elim.trans ((bupd0_mono ?_).trans bupd0_trans)
  refine fupd_wand_frame.trans (bupd0_mono ?_)
  exact sepConj_mono entails_refl (entails_trans wp_val sepConj_emp_r_mpr)

end Wp

end Indirection

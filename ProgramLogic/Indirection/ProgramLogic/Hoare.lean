module

public import Indirection.ProgramLogic.Wp
import all Sep.Xsimpl.Core

public section

open scoped SepLogic

namespace Indirection

open Language

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]
  {Expr Val State Ctx : Type} [Language Expr Val State Ctx] [StateInterp State M]
  [InG M InvF] [InG M RegF] [InG M MaskF] {E E1 E2 : Mask}

namespace Wp

/-! # Hoare triples -/

/-- The Hoare triple -/
@[expose] def hoare (P : HPred M) (e : Expr) (Q : Val → HPred M)
    (E : Mask := ⊤) : HPred M :=
  □ (P -∗ wp true E e Q)

/-! ## Notation -/

syntax:max ppRealGroup(ppGroup("{{" term "}}") ppSpace
  ppIndent(term:max) ppSpace ppGroup("{{" ident ". " term "}}")) : term
syntax:max ppRealGroup(ppGroup("{{" term "}}") ppSpace
  ppIndent(term:max) ppSpace ppGroup("{{" ident ". " term "}}")
  ppSpace ppGroup("@ " term:max)) : term
local macro_rules
  | `({{ $P }} $e {{ $v . $Q }}) =>
    `(hoare $P $e (fun $v => $Q))
  | `({{ $P }} $e {{ $v . $Q }} @ $E) =>
    `(hoare $P $e (fun $v => $Q) $E)

@[app_unexpander hoare]
meta def unexpandHoare : Lean.PrettyPrinter.Unexpander
  | `($_ $P $e $Qf) => do
    let `(fun $v:ident => $Q) := Qf | throw ()
    `({{$P}} $e {{$v. $Q}})
  | `($_ $P $e $Qf $E) => do
    let `(fun $v:ident => $Q) := Qf | throw ()
    match E with
    | `(⊤) => `({{$P}} $e {{$v. $Q}})
    | _ => `({{$P}} $e {{$v. $Q}} @ $E)
  | _ => throw ()

theorem hoare_intro {R P : HPred M} {e : Expr} {Q : Val → HPred M}
    (hpers : R ⊢ □ R) (h : R ⊢ (P -∗ wp true E e Q)) : R ⊢ hoare P e Q E :=
  hpers.trans (persistently_mono h)

theorem hoare_of_wp {P : HPred M} {e : Expr} {Q : Val → HPred M}
    (h : P ⊢ wp true E e Q) : emp ⊢ hoare P e Q E :=
  hoare_intro entails_refl (wand_intro_r (entails_trans (entails_of_eq sepConj_emp_l) h))

theorem hoare_elim {P : HPred M} {e : Expr} {Q : Val → HPred M} :
    (hoare P e Q E ∗ P) ⊢ wp true E e Q :=
  entails_trans (sepConj_mono persistently_elim entails_refl) wand_elim_l

theorem wp_of_hoare {P : HPred M} {e : Expr} {Q : Val → HPred M}
    (h : emp ⊢ hoare P e Q E) : P ⊢ wp true E e Q :=
  entails_trans sepConj_emp_l_mpr (entails_trans (sepConj_mono h entails_refl) hoare_elim)

theorem persistent_hoare {P : HPred M} {e : Expr} {Q : Val → HPred M} :
    Persistent (hoare P e Q E) where
  intro := entails_of_eq persistently_idem
  elim := persistently_elim

/-- Discharge a persistent precondition -/
theorem hoare_persistent_ctx {R P : HPred M} {e : Expr} {Q : Val → HPred M}
    (hR : R ⊢ □ R) :
    (R ∗ hoare (R ∗ P) e Q E) ⊢ hoare P e Q E := by
  apply hoare_intro
  · apply (HPred.and_intro ?_ ?_).trans persistently_and_sep
    · nth_grw 1 [hR]; xsimpl
    · nth_grw 1 [persistent_hoare.intro]; xsimpl
  · apply wand_intro_r
    exact entails_trans (entails_of_eq (by sep_ac : ((R ∗ hoare (R ∗ P) e Q E) ∗ P)
      = (hoare (R ∗ P) e Q E ∗ (R ∗ P)))) hoare_elim

/-! ## 13.1 Structural rules -/

@[gcongr]
theorem hoare_conseq {P1 P2 : HPred M} {e : Expr} {Q1 Q2 : Val → HPred M}
    (hP : P2 ⊢ P1)
    (hQ : ∀ v, Q1 v ⊢ Q2 v) :
    hoare P1 e Q1 E ⊢ hoare P2 e Q2 E :=
  hoare_intro persistent_hoare.intro
    (wand_intro_r (entails_trans (sepConj_mono entails_refl hP)
      (entails_trans (hoare_elim) (wp_mono hQ))))

theorem hoare_fupd_conseq {P1 P2 : HPred M} {e : Expr} {Q1 Q2 : Val → HPred M}
    (hP : P2 ⊢ |={E}=> P1)
    (hQ : ∀ v, Q1 v ⊢ |={E}=> (Q2 v)) :
    hoare P1 e Q1 E ⊢ hoare P2 e Q2 E := by
  refine hoare_intro persistent_hoare.intro (wand_intro_r ?_)
  refine (sepConj_mono entails_refl hP).trans ?_
  refine fupd_frame_l.trans ?_
  refine (fupd_mono hoare_elim).trans ?_
  refine fupd_wp.trans ?_
  exact (wp_mono hQ).trans wp_fupd

theorem hoare_frame {P R : HPred M} {e : Expr} {Φ : Val → HPred M} :
    hoare P e Φ E ⊢ hoare (R ∗ P) e (fun v => R ∗ Φ v) E := by
  apply hoare_intro persistent_hoare.intro
  apply wand_intro_r
  apply entails_trans (entails_of_eq (by sep_ac : (hoare P e Φ E ∗ (R ∗ P))
    = (R ∗ (hoare P e Φ E ∗ P))))
  exact entails_trans (sepConj_mono entails_refl (hoare_elim)) wp_frame

/-- For framing ▷ R across a step, which strips a later even when R is not timeless -/
theorem hoare_frame_step {P R : HPred M} {e : Expr} {Φ : Val → HPred M}
    (hnv : toVal e = none) :
    hoare P e Φ E ⊢ hoare ((▷ R) ∗ P) e (fun v => R ∗ Φ v) E := by
  apply hoare_intro persistent_hoare.intro
  apply wand_intro_r
  apply entails_trans (entails_of_eq (by sep_ac : (hoare P e Φ E ∗ ((▷ R) ∗ P))
    = ((▷ R) ∗ (hoare P e Φ E ∗ P))))
  exact entails_trans (sepConj_mono entails_refl (hoare_elim)) (wp_frame_step hnv)

/-- For removing a later from non-timeless invariant contents -/
theorem hoare_step_fupd {P R : HPred M} {e : Expr} {Φ : Val → HPred M}
    (hnv : toVal e = none) (h : ∀ ι, ι ∈ E2 → ι ∈ E1) :
    hoare P e Φ E2 ⊢
      hoare ((|={E1,E2}=> (▷ (|={E2,E1}=> R))) ∗ P) e (fun v => R ∗ Φ v) E1 := by
  apply hoare_intro persistent_hoare.intro
  apply wand_intro_r
  apply entails_trans (entails_of_eq (by sep_ac :
    (hoare P e Φ E2 ∗ ((|={E1,E2}=> (▷ (|={E2,E1}=> R))) ∗ P))
      = ((|={E1,E2}=> (▷ (|={E2,E1}=> R))) ∗ (hoare P e Φ E2 ∗ P))))
  exact entails_trans (sepConj_mono entails_refl (hoare_elim)) (wp_step_fupd hnv h)

theorem hoare_ramified {X P1 P2 : HPred M} {e : Expr} {Q1 Q2 : Val → HPred M}
    {R : HPred M}
    (spec : X ⊢ hoare P1 e Q1 E)
    (hpre : P2 ⊢ P1 ∗ R)
    (hpost : ∀ v, (Q1 v ∗ R) ⊢ Q2 v) :
    X ⊢ hoare P2 e Q2 E :=
  entails_trans spec (entails_trans (hoare_frame (R := R))
    (hoare_conseq (entails_trans hpre (entails_of_eq (sepConj_comm)))
      (fun v => entails_trans (entails_of_eq (sepConj_comm)) (hpost v))))

@[gcongr]
theorem hoare_pre {P1 P2 : HPred M} {e : Expr} {Q : Val → HPred M} (hP : P2 ⊢ P1) :
    hoare P1 e Q E ⊢ hoare P2 e Q E :=
  hoare_conseq hP (fun _ => entails_refl)

@[gcongr]
theorem hoare_post {P : HPred M} {e : Expr} {Q1 Q2 : Val → HPred M}
    (hQ : ∀ v, Q1 v ⊢ Q2 v) :
    hoare P e Q1 E ⊢ hoare P e Q2 E :=
  hoare_conseq entails_refl hQ

/-- For doing basic updats in the precondition -/
theorem hoare_pre_bupd {P P' : HPred M} {e : Expr} {Q : Val → HPred M}
    (hP : P ⊢ |==> P')
    (h : (emp : HPred M) ⊢ hoare P' e Q E) :
    (emp : HPred M) ⊢ hoare P e Q E :=
  h.trans (hoare_fupd_conseq (hP.trans bupd_fupd) (fun _ => fupd_intro))

theorem hoare_ex {B : Type} {Φ : B → HPred M} {e : Expr} {Q : Val → HPred M}
    (h : ∀ b, (emp : HPred M) ⊢ hoare (Φ b) e Q E) :
    (emp : HPred M) ⊢ hoare (∃ₛ b, Φ b) e Q E := by
  refine hoare_of_wp ?_
  rintro k ⟨b, hb⟩
  exact wp_of_hoare (h b) k hb

theorem hoare_false {e : Expr} {Q : Val → HPred M} : (emp : HPred M) ⊢
    hoare (Falseₕ : HPred M) e Q E :=
  hoare_of_wp HPred.false_elim

theorem hoare_absurd {P : HPred M} {e : Expr} {Q : Val → HPred M}
    (h : P ⊢ |==> Falseₕ) :
    (emp : HPred M) ⊢ hoare P e Q E :=
  hoare_pre_bupd h hoare_false

theorem hoare_or {A B : HPred M} {e : Expr} {Q : Val → HPred M}
    (hA : (emp : HPred M) ⊢ hoare A e Q E)
    (hB : (emp : HPred M) ⊢ hoare B e Q E) :
    (emp : HPred M) ⊢ hoare (A ∨ₕ B) e Q E :=
  hoare_of_wp (HPred.or_elim (wp_of_hoare hA) (wp_of_hoare hB))

/-- **Pure precondition on the left.**  Eliminate a pure fact conjoined with
`emp` to the left of the precondition. -/
theorem hoare_pure_sep_l {P : Prop} {R : HPred M} {e : Expr} {Q : Val → HPred M}
    (h : P → (emp : HPred M) ⊢ hoare R e Q E) :
    (emp : HPred M) ⊢ hoare (⌜P⌝ ∗ R) e Q E :=
  hoare_of_wp (sepConj_pure_elim_l (fun hP => wp_of_hoare (h hP)))

theorem hoare_pre_diamond {P : HPred M} {e : Expr} {Q : Val → HPred M} :
    hoare P e Q E ⊢ hoare (◇ P) e Q E :=
  hoare_fupd_conseq fupd_diamond (fun _ => fupd_intro)

theorem hoare_pre_later {P : HPred M} {e : Expr} {Q : Val → HPred M}
    [Timeless P] :
    hoare P e Q E ⊢ hoare (▷ P) e Q E :=
  hoare_fupd_conseq fupd_timeless (fun _ => fupd_intro)

theorem hoare_pre_strip_l {P P' F : HPred M} {e : Expr} {Q : Val → HPred M}
    (hs : P ⊢ ◇ P') :
    hoare (P' ∗ F) e Q E ⊢ hoare (P ∗ F) e Q E :=
  entails_trans hoare_pre_diamond
    (hoare_pre (entails_trans (sepConj_mono hs HPred.diamond_intro) diamond_sepConj))

theorem hoare_pre_later_l {P F : HPred M} {e : Expr} {Q : Val → HPred M} [Timeless P] :
    hoare (P ∗ F) e Q E ⊢ hoare ((▷ P) ∗ F) e Q E :=
  hoare_pre_strip_l (later_timeless P)

theorem hoare_bind_ctx {P : HPred M} {e : Expr} {F : Ctx}
    {R : Val → HPred M} {Q : Val → HPred M}
    (h1 : (emp : HPred M) ⊢ {{P}} e {{v. R v}} @ E)
    (h2 : ∀ v, (emp : HPred M) ⊢ {{R v}} (fill F (ofVal (Expr := Expr) v)) {{w. Q w}} @ E) :
    (emp : HPred M) ⊢ {{P}} (fill F e) {{w. Q w}} @ E :=
  hoare_of_wp (entails_trans (wp_of_hoare h1)
    (entails_trans (wp_mono (fun v => wp_of_hoare (h2 v))) wp_bind_ctx))

theorem hoare_bind_ctxs {P : HPred M} {e : Expr} {K : Ctx} {Ks : List Ctx}
    {R : Val → HPred M} {Q : Val → HPred M}
    (h1 : (emp : HPred M) ⊢ {{P}} e {{v. R v}} @ E)
    (h2 : ∀ v, (emp : HPred M) ⊢
      {{R v}} (fills (K :: Ks) (ofVal (Expr := Expr) v)) {{w. Q w}} @ E) :
    (emp : HPred M) ⊢ {{P}} (fills (K :: Ks) e) {{w. Q w}} @ E :=
  hoare_of_wp (entails_trans (wp_of_hoare h1)
    (entails_trans (wp_mono (fun v => wp_of_hoare (h2 v))) wp_bind_ctxs))

theorem hoare_pure_step {P : HPred M} {e e0 : Expr} {Q : Val → HPred M}
    (hnv : toVal e = none)
    (hstep : ∀ σ, step e σ e0 σ [])
    (hdet : ∀ σ e' σ' fs, step e σ e' σ' fs → e' = e0 ∧ σ' = σ ∧ fs = [])
    (h : (emp : HPred M) ⊢ {{P}} e0 {{v. Q v}} @ E) : (emp : HPred M) ⊢ {{P}} e {{v. Q v}} @ E :=
  hoare_of_wp (entails_trans (wp_of_hoare h) (wp_pure hnv hstep hdet))

theorem hoare_pure_later [Inhabited State] {e e0 : Expr} [PureCtx e e0] {P Q : HPred M}
    {Φ : Val → HPred M}
    (h : (emp : HPred M) ⊢ {{Q ∗ P}} e0 {{w. Φ w}} @ E) :
    (emp : HPred M) ⊢ {{(▷ Q) ∗ P}} e {{w. Φ w}} @ E :=
  hoare_of_wp (wp_pure_redex_later (wp_of_hoare h))

theorem hoare_inv_open_l {e : Expr} [inst : Atomic e] {ι : Loc} {P Q : HPred M}
    {R : Val → HPred M}
    (hι : ι ∈ E) :
    hoare ((▷ P) ∗ Q) e (fun v => (▷ P) ∗ R v) (E \ {ι}) ⊢
      hoare (ownInv ι P ∗ Q) e R E := by
  set H : HPred M := hoare ((▷ P) ∗ Q) e (fun v => (▷ P) ∗ R v) (E \ {ι}) with hH
  apply hoare_intro persistent_hoare.intro
  apply wand_intro_r
  simp only [Xsimpl.fold_sepConj]
  grw [show (H ∗ (ownInv ι P ∗ Q)) ⊢ (ownInv ι P ∗ (H ∗ Q)) from entails_of_eq (by sep_ac)]
  grw [sepStar_mono (show (ownInv ι P : HPred M) ⊢ _ from ownInv_acc hι) entails_refl]
  grw [fupd_frame_r]
  grw [← wp_atomic (E1 := E) (E2 := E \ {ι})]
  apply fupd_mono
  set C : HPred M := (▷ P) -∗ |={E \ {ι}, E}=> emp with hC
  grw [show ((((▷ P) ∗ C) ∗ (H ∗ Q))) ⊢ (C ∗ (H ∗ ((▷ P) ∗ Q)))
    from entails_of_eq (by sep_ac)]
  grw [sepStar_mono entails_refl (hoare_elim)]
  grw [wp_frame]
  apply wp_mono
  intro v
  grw [show (C ∗ ((▷ P) ∗ R v)) ⊢ ((C ∗ (▷ P)) ∗ R v) from entails_of_eq (by sep_ac)]
  grw [sepStar_mono sepStar_wand_elim_l entails_refl]
  exact entails_trans fupd_frame_r (fupd_mono (entails_of_eq sepConj_emp_l))

/-- Invariant opening (and closing) -/
theorem hoare_inv_open {e : Expr} [Atomic e] {ι : Loc} {P : HPred M}
    {R : Val → HPred M}
    (hι : ι ∈ E) :
    hoare (▷ P) e (fun v => (▷ P) ∗ R v) (E \ {ι}) ⊢ hoare (ownInv ι P) e R E := by
  have h := hoare_inv_open_l (P := P) (Q := emp) (R := R) (e := e) hι
  rwa [show ((▷ P) ∗ emp) = ▷ P from sepConj_emp_r,
    show (ownInv ι P ∗ emp) = ownInv ι P from sepConj_emp_r] at h

theorem hoare_inv_alloc_l {e : Expr} {P F : HPred M} {Q : Val → HPred M}
    (h : ∀ ι : Loc, (emp : HPred M) ⊢ hoare (ownInv ι P ∗ F) e Q E) :
    (emp : HPred M) ⊢ hoare ((▷ P) ∗ F) e Q E := by
  refine hoare_of_wp (entails_trans ?_ fupd_wp)
  grw [sepStar_mono (ownInv_alloc (E := E)) entails_refl]
  grw [fupd_frame_r]
  apply fupd_mono
  exact ex_sep_elim (fun ι => wp_of_hoare (h ι))

/-- Invariant allocation -/
theorem hoare_inv_alloc {e : Expr} {P : HPred M} {Q : Val → HPred M}
    (h : ∀ ι : Loc, (emp : HPred M) ⊢ hoare (ownInv ι P) e Q E) :
    (emp : HPred M) ⊢ hoare (▷ P) e Q E := by
  grw [← hoare_pre (sepStar_emp_r_mpr)]
  apply hoare_inv_alloc_l; intro ι
  rw [show (ownInv ι P ∗ emp) = ownInv ι P from sepConj_emp_r]
  exact h ι

/-! ## Löb induction -/

theorem hoare_loeb_apply {A : Type} {Pf : A → HPred M} {ef : A → Expr}
    {Φ : A → Val → HPred M} (x : A) :
    (emp : HPred M) ⊢
      {{(∀ₕ y. hoare (Pf y) (ef y) (Φ y) E) ∗ Pf x}} (ef x) {{v. Φ x v}} @ E :=
  hoare_of_wp
    (entails_trans (sepConj_mono (HPred.all_elim x) entails_refl) (hoare_elim))

/-- Löb induction -/
theorem hoare_loeb {A : Type} {Pf : A → HPred M} {ef : A → Expr}
    {Φ : A → Val → HPred M}
    (h : ∀ x, (emp : HPred M) ⊢
      {{(▷ (∀ₕ y. hoare (Pf y) (ef y) (Φ y) E)) ∗ Pf x}} (ef x) {{v. Φ x v}} @ E) :
    ∀ x, (emp : HPred M) ⊢ {{Pf x}} (ef x) {{v. Φ x v}} @ E := by
  have hT : (emp : HPred M) ⊢ ∀ₕ y. hoare (Pf y) (ef y) (Φ y) E :=
    HPred.goedel_loeb (HPred.all_intro (fun x =>
      hoare_intro (loeb_ctx_boxed (HPred.all_intro
          (fun y => (HPred.all_elim y).trans persistent_hoare.intro))) (wand_intro_r
        (entails_trans (sepConj_mono HPred.and_elim_r entails_refl) (wp_of_hoare (h x))))))
  intro x
  exact hoare_of_wp (entails_trans (sepConj_emp_l_mpr)
    (entails_trans (sepConj_mono hT entails_refl)
      (wp_of_hoare (hoare_loeb_apply x))))

attribute [irreducible] hoare

end Wp

end Indirection

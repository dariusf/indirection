import Indirection.ProgramLogic.Wp
import Indirection.ProgramLogic.HeapLang.Lang
import Indirection.ProgramLogic.HeapLang.Heap
import Indirection.ProgramLogic.HeapLang.PureStep

open scoped SepLogic

namespace Indirection

/-! # Rules for HeapLang -/

local notation "wp" => (Indirection.wp (Expr := Expr))

export Language (reducible PoolStep PoolStepsN Atomic PureCtx)
export Wp (wp_unfold wp_ne wp_mono wp_frame wp_unfold_val wp_unfold_nonval wp_val_elim wp_nonval_elim fupd_wp bupd_wp wp_fupd wp_bind_gen wp_bind_ctx wp_atomic wp_mask_mono wp_stuck_weaken wp_strong_mono wp_pure_redex wp_pure_redex_later wp_lift_step wp_step_fupd wp_frame_step wp_stuck wp_pure wp_pure_frame_later)

section
variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

/-- Sugar for having to say all the memberships. -/
class StdRA (M : Type → Type) [∀ P, RA (M P)] extends RAFunctor M where
  «inv» : InG M InvF
  reg : InG M RegF
  mask : InG M MaskF
  heapVal : InG M (HeapF Val)

instance {M : Type → Type} [∀ P, RA (M P)] [StdRA M] : InG M InvF := StdRA.inv
instance {M : Type → Type} [∀ P, RA (M P)] [StdRA M] : InG M RegF := StdRA.reg
instance {M : Type → Type} [∀ P, RA (M P)] [StdRA M] : InG M MaskF := StdRA.mask
instance {M : Type → Type} [∀ P, RA (M P)] [StdRA M] : InG M (HeapF Val) := StdRA.heapVal

instance (priority := low) {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]
    [InG M InvF] [InG M RegF] [InG M MaskF] [InG M (HeapF Val)] :
    StdRA M :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

section WP

variable [InG M InvF] [InG M RegF] [InG M MaskF] [InG M (HeapF Val)]
variable {E : Mask}
variable {s : Bool}

theorem wp_val {v : Val} {Φ : Val → HPred M} : Φ v ⊢ wp s E (.val v) Φ :=
  Wp.wp_val (M := M) (Expr := Expr) (s := s) (E := E) (v := v) (Φ := Φ)

theorem wp_val_fupd {v : Val} {Φ : Val → HPred M} :
    (|={E}=> (Φ v)) ⊢ wp s E (.val v) Φ :=
  Wp.wp_val_fupd (M := M) (Expr := Expr) (s := s) (E := E) (v := v) (Φ := Φ)

theorem wp_recf {f x : Binder} {e : Expr} {Φ : Val → HPred M} :
    wp s E (.val (.recv f x e)) Φ ⊢ wp s E (.recf f x e) Φ :=
  wp_pure_redex

theorem wp_rec {f x : Binder} {body : Expr} {v : Val} {Φ : Val → HPred M} :
    wp s E (recUnfold f x body v) Φ ⊢ wp s E (.app (.val (.recv f x body)) (.val v)) Φ := by
  have := beta_redex f x body v
  exact wp_pure_redex

theorem wp_let {x : Binder} {v : Val} {e2 : Expr} {Φ : Val → HPred M} :
    wp s E (Expr.subst' x v e2) Φ ⊢ wp s E (.letin x (.val v) e2) Φ :=
  wp_pure_redex

theorem wp_ifz_zero {e1 e2 : Expr} {Φ : Val → HPred M} :
    wp s E e1 Φ ⊢ wp s E (.ifz (.val (.int 0)) e1 e2) Φ :=
  wp_pure_redex

theorem wp_ifz_nz {m : ℤ} {e1 e2 : Expr} {Φ : Val → HPred M} (hm : m ≠ 0) :
    wp s E e2 Φ ⊢ wp s E (.ifz (.val (.int m)) e1 e2) Φ := by
  have := ifz_nz_redex hm e1 e2
  exact wp_pure_redex

theorem wp_add {m p : ℤ} {Φ : Val → HPred M} :
    wp s E (.val (.int (m + p))) Φ ⊢ wp s E (.add (.val (.int m)) (.val (.int p))) Φ :=
  wp_pure_redex

theorem wp_le {m p : ℤ} {Φ : Val → HPred M} :
    wp s E (.val (.int (if m ≤ p then 0 else 1))) Φ ⊢
      wp s E (.le (.val (.int m)) (.val (.int p))) Φ :=
  wp_pure_redex

theorem wp_eq {m p : ℤ} {Φ : Val → HPred M} :
    wp s E (.val (.int (if m = p then 0 else 1))) Φ ⊢
      wp s E (.eq (.val (.int m)) (.val (.int p))) Φ :=
  wp_pure_redex

theorem wp_mul {m p : ℤ} {Φ : Val → HPred M} :
    wp s E (.val (.int (m * p))) Φ ⊢ wp s E (.mul (.val (.int m)) (.val (.int p))) Φ :=
  wp_pure_redex

theorem wp_pair {v1 v2 : Val} {Φ : Val → HPred M} :
    wp s E (.val (.pairv v1 v2)) Φ ⊢ wp s E (.pair (.val v1) (.val v2)) Φ :=
  wp_pure_redex

theorem wp_fst {v1 v2 : Val} {Φ : Val → HPred M} :
    wp s E (.val v1) Φ ⊢ wp s E (.fst (.val (.pairv v1 v2))) Φ :=
  wp_pure_redex

theorem wp_snd {v1 v2 : Val} {Φ : Val → HPred M} :
    wp s E (.val v2) Φ ⊢ wp s E (.snd (.val (.pairv v1 v2))) Φ :=
  wp_pure_redex

theorem wp_inj1 {v : Val} {Φ : Val → HPred M} :
    wp s E (.val (.inj1 v)) Φ ⊢ wp s E (.inj1 (.val v)) Φ :=
  wp_pure_redex

theorem wp_inj2 {v : Val} {Φ : Val → HPred M} :
    wp s E (.val (.inj2 v)) Φ ⊢ wp s E (.inj2 (.val v)) Φ :=
  wp_pure_redex

theorem wp_case_inl {v : Val} {x1 x2 : Binder} {e1 e2 : Expr} {Φ : Val → HPred M} :
    wp s E (Expr.subst' x1 v e1) Φ ⊢ wp s E (.case (.val (.inj1 v)) x1 e1 x2 e2) Φ :=
  wp_pure_redex

theorem wp_case_inr {v : Val} {x1 x2 : Binder} {e1 e2 : Expr} {Φ : Val → HPred M} :
    wp s E (Expr.subst' x2 v e2) Φ ⊢ wp s E (.case (.val (.inj2 v)) x1 e1 x2 e2) Φ :=
  wp_pure_redex

theorem wp_bind {x : Binder} {e e2 : Expr} {Φ : Val → HPred M} :
    wp s E e (fun v => wp s E (Expr.subst' x v e2) Φ) ⊢ wp s E (.letin x e e2) Φ := by
  have h := wp_bind_ctx (Expr := Expr) (M := M) (s := s) (E := E) (e := e)
    (F := Frame.letK x e2) (Φ := Φ)
  exact entails_trans (wp_mono (fun _ => wp_let)) h

theorem wp_lift_atomic {e : Expr} {A : HPred M} {Φ : Val → HPred M}
    (hnv : Language.toVal e = none)
    (hred : ∀ (σ : PHeap) (k : Knot M), ((stInterp σ : HPred M) ∗ A) k →
      Language.reducible e σ)
    (hstep : ∀ (σ σ' : PHeap) (e' : Expr) (fs : List Expr), Step e σ e' σ' fs →
      (stInterp σ ∗ A) ⊢ |==> (∃ₛ v, ⌜e' = .val v ∧ fs = []⌝ ∗ (stInterp σ' ∗ Φ v))) :
    A ⊢ wp s E e Φ := by
  grw [← wp_lift_step (A := A) hnv hred ?_]
  · exact HPred.later_intro
  intro σ σ' e' fs hs
  grw [hstep σ σ' e' fs hs]
  apply bupd_mono
  apply HPred.ex_elim; intro v
  apply sepConj_pure_elim_l; rintro ⟨rfl, rfl⟩
  simp only [forkWPs_nil]
  grw [← sepStar_emp_r_mpr]
  exact sepConj_mono entails_refl wp_val

theorem wp_ref {v : Val} :
    (emp : HPred M) ⊢
      wp s E (.ref (.val v)) (fun w => ∃ₛ l, ⌜w = .loc l⌝ ∗ ptsto l v) := by
  apply wp_lift_atomic rfl
  · intro σ _ _
    obtain ⟨l, hl⟩ := RAMap.exists_fresh σ
    exact ⟨_, _, _, Step.head (Head.ref v σ l hl)⟩
  · intro σ σ' e' fs hstep
    cases Step.val_head hstep with
    | ref v2 σ2 l hl =>
      grw [entails_of_eq (SepLogic.star_emp_r _)]
      rw [stInterp_eq]
      grw [heap_alloc (v := v) hl]
      apply bupd_mono
      refine entails_trans ?_ (HPred.ex_intro (.loc l))
      apply sepConj_pure_intro_l ⟨rfl, rfl⟩
      apply sepConj_mono entails_refl
      refine entails_trans ?_ (HPred.ex_intro l)
      exact sepConj_pure_intro_l rfl entails_refl

theorem wp_fork {e : Expr} {Ψ : Val → HPred M} :
    (wp s ⊤ e (fun _ => Trueₕ) ∗ Ψ .unit) ⊢ wp s E (.fork e) Ψ := by
  grw [← wp_lift_step (A := wp s ⊤ e (fun _ => Trueₕ) ∗ Ψ .unit) rfl
    (fun σ _ _ => ⟨_, _, _, Step.head (Head.fork e σ)⟩) ?_]
  · exact HPred.later_intro
  intro σ σ' e' fs hstep
  cases step_fork hstep with
  | fork e2 σ2 =>
    grw [← bupd_intro]
    sl_perm (stInterp σ ∗ Ψ .unit) ∗ wp s ⊤ e (fun _ => Trueₕ)
    exact sepConj_mono (sepConj_mono entails_refl (wp_val (v := .unit) (Φ := Ψ))) (sepConj_emp_r_mpr)

theorem wp_load {l : Loc} {v : Val} :
    (ptsto l v : HPred M) ⊢
      wp s E (.load (.val (.loc l)))
        (fun w => ⌜w = v⌝ ∗ ptsto l v) := by
  apply wp_lift_atomic rfl
  · intro σ k hk
    exact ⟨_, _, _, Step.head (Head.load l v σ (ptsto_agree _ hk))⟩
  · intro σ σ' e' fs hstep
    apply ptsto_agree_elim; intro hσl
    cases Step.val_head hstep with
    | load _ v2 _ hσ2 =>
      obtain rfl : v2 = v := by have h := hσ2.symm.trans hσl; simpa using h
      grw [← bupd_intro]
      refine entails_trans ?_ (HPred.ex_intro v2)
      apply sepConj_pure_intro_l ⟨rfl, rfl⟩
      apply sepConj_mono entails_refl
      exact sepConj_pure_intro_l rfl entails_refl

theorem wp_store {l : Loc} {v0 w : Val} :
    (ptsto l v0 : HPred M) ⊢
      wp s E (.store (.val (.loc l)) (.val w))
        (fun r => ⌜r = .unit⌝ ∗ ptsto l w) := by
  apply wp_lift_atomic rfl
  · intro σ _ _; exact ⟨_, _, _, Step.head (Head.store l w σ)⟩
  · intro σ σ' e' fs hstep
    cases Step.val_head hstep with
    | store _ _ _ =>
      rw [stInterp_eq]
      grw [heap_upd (w := w)]
      apply bupd_mono
      refine entails_trans ?_ (HPred.ex_intro .unit)
      apply sepConj_pure_intro_l ⟨rfl, rfl⟩
      apply sepConj_mono entails_refl
      exact sepConj_pure_intro_l rfl entails_refl

theorem wp_faa {l : Loc} {nn m : ℤ} :
    (ptsto l (.int nn : Val) : HPred M) ⊢
      wp s E (.faa (.val (.loc l)) (.val (.int m)))
        (fun w => ⌜w = .int nn⌝ ∗ ptsto l (.int (nn + m) : Val)) := by
  apply wp_lift_atomic rfl
  · intro σ k hk
    exact ⟨_, _, _, Step.head (Head.faa l nn m σ (ptsto_agree _ hk))⟩
  · intro σ σ' e' fs hstep
    apply ptsto_agree_elim; intro hσl
    cases Step.val_head hstep with
    | faa lx mx kx σx hσx =>
      obtain rfl : mx = nn := by have h := hσx.symm.trans hσl; simpa using h
      rw [stInterp_eq]
      grw [heap_upd (w := (.int (mx + m) : Val))]
      apply bupd_mono
      refine entails_trans ?_ (HPred.ex_intro (.int mx))
      apply sepConj_pure_intro_l ⟨rfl, rfl⟩
      apply sepConj_mono entails_refl
      exact sepConj_pure_intro_l rfl entails_refl

theorem wp_cas {l : Loc} {v v1 v2 : Val} :
    (ptsto l v : HPred M) ⊢
      wp s E (.cas (.val (.loc l)) (.val v1) (.val v2))
        (fun w => ⌜w = .int (casRes v1 v)⌝ ∗ ptsto l (casNew v1 v2 v)) := by
  apply wp_lift_atomic rfl
  · intro σ k hk
    have hσl : σ.lookup l = some (Ex.ex v) := ptsto_agree _ hk
    by_cases hv : v = v1
    · subst hv; exact ⟨_, _, _, Step.head (Head.cas_succ l v v2 σ hσl)⟩
    · exact ⟨_, _, _, Step.head (Head.cas_fail l v v1 v2 σ hσl hv)⟩
  · intro σ σ' e' fs hstep
    apply ptsto_agree_elim; intro hσl
    cases Step.val_head hstep with
    | cas_succ _ _ _ _ hσ2 =>
      obtain rfl : v1 = v := by have hh := hσ2.symm.trans hσl; simpa using hh
      rw [stInterp_eq]
      grw [heap_upd (w := v2)]
      apply bupd_mono
      refine entails_trans ?_ (HPred.ex_intro (.int 0))
      apply sepConj_pure_intro_l ⟨rfl, rfl⟩
      apply sepConj_mono entails_refl
      exact sepConj_pure_intro_l (show (Lang.Val.int 0 : Val) = .int (casRes v1 v1) by simp)
        (by rw [casNew_succ])
    | cas_fail _ v0 _ _ _ hσ2 hne =>
      obtain rfl : v0 = v := by have hh := hσ2.symm.trans hσl; simpa using hh
      grw [← bupd_intro]
      refine entails_trans ?_ (HPred.ex_intro (.int 1))
      apply sepConj_pure_intro_l ⟨rfl, rfl⟩
      apply sepConj_mono entails_refl
      exact sepConj_pure_intro_l
        (show (Lang.Val.int 1 : Val) = .int (casRes v1 v0) by rw [casRes_fail hne])
        (entails_of_eq (by rw [casNew_fail hne]))

end WP

end

end Indirection

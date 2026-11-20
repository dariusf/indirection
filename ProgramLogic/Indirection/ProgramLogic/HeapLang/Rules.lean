import Indirection.ProgramLogic.Hoare
import Indirection.ProgramLogic.HeapLang.WpRules

open scoped SepLogic

namespace Indirection

local notation "wp" => (Indirection.wp (Expr := Expr))

section
variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]
variable [InG M InvF] [InG M RegF] [InG M MaskF] [InG M (HeapF Val)]
variable {E : Mask}
variable {s : Bool}

notation "hoare" => @Wp.hoare _ _ _ Expr Val PHeap Frame _ _ _ _ _

macro_rules
  | `({{ $P }} $e {{ $v . $Q }}) =>
    `(Wp.hoare (Expr := Expr) (Val := Val) (State := PHeap) (Ctx := Frame) $P $e (fun $v => $Q))
  | `({{ $P }} $e {{ $v . $Q }} @ $E) =>
    `(Wp.hoare (Expr := Expr) (Val := Val) (State := PHeap) (Ctx := Frame) $P $e (fun $v => $Q) $E)

export Wp (hoare_inv_alloc_l hoare_inv_alloc hoare_intro persistent_hoare hoare_elim hoare_persistent_ctx hoare_of_wp wp_of_hoare hoare_conseq hoare_frame hoare_pre hoare_post hoare_pre_diamond hoare_pre_later hoare_pre_strip_l hoare_pre_later_l hoare_ramified hoare_pre_bupd hoare_ex hoare_false hoare_absurd hoare_or hoare_pure_sep_l hoare_inv_open_l hoare_inv_open hoare_loeb_apply hoare_loeb hoare_pure_later hoare_step_fupd hoare_frame_step hoare_pure_step)

theorem hoare_bind_ctx {P : HPred M} {e : Expr} {F : Frame}
    {R : Val → HPred M} {Q : Val → HPred M}
    (h1 : (emp : HPred M) ⊢ {{P}} e {{v. R v}} @ E)
    (h2 : ∀ v, (emp : HPred M) ⊢ {{R v}} (F.fill (.val v)) {{w. Q w}} @ E) :
    (emp : HPred M) ⊢ {{P}} (F.fill e) {{w. Q w}} @ E :=
  Wp.hoare_bind_ctx h1 h2

def Frame.fills (Fs : List Frame) (e : Expr) : Expr := Fs.foldr Frame.fill e

theorem hoare_bind_ctxs {P : HPred M} {e : Expr} {F : Frame} {Fs : List Frame}
    {R : Val → HPred M} {Q : Val → HPred M}
    (h1 : (emp : HPred M) ⊢ {{P}} e {{v. R v}} @ E)
    (h2 : ∀ v, (emp : HPred M) ⊢ {{R v}} (Frame.fills (F :: Fs) (.val v)) {{w. Q w}} @ E) :
    (emp : HPred M) ⊢ {{P}} (Frame.fills (F :: Fs) e) {{w. Q w}} @ E :=
  Wp.hoare_bind_ctxs h1 h2

theorem hoare_val {v : Val} :
    (emp : HPred M) ⊢ {{ emp }} (.val v) {{w. ⌜w = v⌝}} @ E :=
  hoare_of_wp (entails_trans (by xsimpl) (wp_val (Φ := fun w => ⌜w = v⌝)))

theorem hoare_bind {P : HPred M} {e1 e2 : Expr}
    {R : Val → HPred M} {Q : Val → HPred M}
    (h1 : (emp : HPred M) ⊢ {{P}} e1 {{v. R v}} @ E)
    (h2 : ∀ v, (emp : HPred M) ⊢ {{R v}} (Expr.subst0 e2 (.val v)) {{w. Q w}} @ E) :
    (emp : HPred M) ⊢ {{P}} (.letin e1 e2) {{w. Q w}} @ E :=
  hoare_of_wp (entails_trans (wp_of_hoare h1)
    (entails_trans (wp_mono (fun v => wp_of_hoare (h2 v))) wp_bind))

theorem hoare_beta {P : HPred M} {body : Expr} {v : Val}
    {Q : Val → HPred M}
    (h : (emp : HPred M) ⊢ {{P}} (Expr.subst0 body (.val v)) {{w. Q w}} @ E) :
    (emp : HPred M) ⊢ {{P}} (.app (.val (.clos body)) (.val v)) {{w. Q w}} @ E :=
  hoare_of_wp (entails_trans (wp_of_hoare h) wp_beta)

theorem hoare_rec {P : HPred M} {body : Expr} {v : Val}
    {Q : Val → HPred M}
    (h : (emp : HPred M) ⊢ {{P}} (recUnfold body v) {{w. Q w}} @ E) :
    (emp : HPred M) ⊢ {{P}} (.app (.val (.recc body)) (.val v)) {{w. Q w}} @ E :=
  hoare_of_wp (entails_trans (wp_of_hoare h) wp_rec)

theorem hoare_let {P : HPred M} {v : Val} {e2 : Expr}
    {Q : Val → HPred M}
    (h : (emp : HPred M) ⊢ {{P}} (Expr.subst0 e2 (.val v)) {{w. Q w}} @ E) :
    (emp : HPred M) ⊢ {{P}} (.letin (.val v) e2) {{w. Q w}} @ E :=
  hoare_of_wp (entails_trans (wp_of_hoare h) wp_let)

theorem hoare_ifz_zero {P : HPred M} {e1 e2 : Expr}
    {Q : Val → HPred M}
    (h : (emp : HPred M) ⊢ {{P}} e1 {{w. Q w}} @ E) :
    (emp : HPred M) ⊢ {{P}} (.ifz (.val (.int 0)) e1 e2) {{w. Q w}} @ E :=
  hoare_of_wp (entails_trans (wp_of_hoare h) wp_ifz_zero)

theorem hoare_ifz_nz {P : HPred M} {m : ℤ} {e1 e2 : Expr}
    {Q : Val → HPred M} (hm : m ≠ 0)
    (h : (emp : HPred M) ⊢ {{P}} e2 {{w. Q w}} @ E) :
    (emp : HPred M) ⊢ {{P}} (.ifz (.val (.int m)) e1 e2) {{w. Q w}} @ E :=
  hoare_of_wp (entails_trans (wp_of_hoare h) (wp_ifz_nz hm))

theorem hoare_pure_val {e : Expr} {r : Val} [PureCtx e (.val r)] :
    (emp : HPred M) ⊢ {{ emp }} e {{w. ⌜w = r⌝}} @ E :=
  hoare_of_wp (entails_trans (HPred.prop_intro rfl)
    (entails_trans (wp_val (Φ := fun w => ⌜w = r⌝)) wp_pure_redex))

theorem hoare_add {m p : ℤ} :
    (emp : HPred M) ⊢ {{ emp }} (.add (.val (.int m)) (.val (.int p))) {{w. ⌜w = .int (m + p)⌝}} @ E :=
  hoare_pure_val

theorem hoare_mul {m p : ℤ} :
    (emp : HPred M) ⊢ {{ emp }} (.mul (.val (.int m)) (.val (.int p))) {{w. ⌜w = .int (m * p)⌝}} @ E :=
  hoare_pure_val

theorem hoare_le {m p : ℤ} :
    (emp : HPred M) ⊢ {{ emp }} (.le (.val (.int m)) (.val (.int p)))
      {{w. ⌜w = .int (if m ≤ p then 0 else 1)⌝}} @ E :=
  hoare_pure_val

theorem hoare_eq {m p : ℤ} :
    (emp : HPred M) ⊢ {{ emp }} (.eq (.val (.int m)) (.val (.int p)))
      {{w. ⌜w = .int (if m = p then 0 else 1)⌝}} @ E :=
  hoare_pure_val

theorem hoare_pair {v1 v2 : Val} :
    (emp : HPred M) ⊢ {{ emp }} (.pair (.val v1) (.val v2)) {{w. ⌜w = .pairv v1 v2⌝}} @ E :=
  hoare_pure_val

theorem hoare_fst {v1 v2 : Val} :
    (emp : HPred M) ⊢ {{ emp }} (.fst (.val (.pairv v1 v2))) {{w. ⌜w = v1⌝}} @ E :=
  hoare_pure_val

theorem hoare_snd {v1 v2 : Val} :
    (emp : HPred M) ⊢ {{ emp }} (.snd (.val (.pairv v1 v2))) {{w. ⌜w = v2⌝}} @ E :=
  hoare_pure_val

theorem hoare_inj1 {v : Val} :
    (emp : HPred M) ⊢ {{ emp }} (.inj1 (.val v)) {{w. ⌜w = .inj1 v⌝}} @ E :=
  hoare_pure_val

theorem hoare_inj2 {v : Val} :
    (emp : HPred M) ⊢ {{ emp }} (.inj2 (.val v)) {{w. ⌜w = .inj2 v⌝}} @ E :=
  hoare_pure_val

theorem hoare_case_inl {P : HPred M} {v : Val} {e1 e2 : Expr} {Q : Val → HPred M}
    (h : (emp : HPred M) ⊢ {{P}} (Expr.subst0 e1 (.val v)) {{w. Q w}} @ E) :
    (emp : HPred M) ⊢ {{P}} (.case (.val (.inj1 v)) e1 e2) {{w. Q w}} @ E :=
  hoare_of_wp (entails_trans (wp_of_hoare h) wp_case_inl)

theorem hoare_case_inr {P : HPred M} {v : Val} {e1 e2 : Expr} {Q : Val → HPred M}
    (h : (emp : HPred M) ⊢ {{P}} (Expr.subst0 e2 (.val v)) {{w. Q w}} @ E) :
    (emp : HPred M) ⊢ {{P}} (.case (.val (.inj2 v)) e1 e2) {{w. Q w}} @ E :=
  hoare_of_wp (entails_trans (wp_of_hoare h) wp_case_inr)

theorem hoare_ref {v : Val} :
    (emp : HPred M) ⊢
        hoare emp (.ref (.val v))
          (fun w : Val => ∃ₛ l, ⌜w = .loc l⌝ ∗ ptsto l v) E :=
  hoare_of_wp wp_ref

theorem hoare_load {l : Loc} {v : Val} :
    (emp : HPred M) ⊢
        hoare (ptsto l v) (.load (.val (.loc l)))
          (fun w => ⌜w = v⌝ ∗ ptsto l v) E :=
  hoare_of_wp wp_load

theorem hoare_store {l : Loc} {v0 w : Val} :
    (emp : HPred M) ⊢
        hoare (ptsto l v0) (.store (.val (.loc l)) (.val w))
          (fun r : Val => ⌜r = .unit⌝ ∗ ptsto l w) E :=
  hoare_of_wp wp_store

theorem hoare_faa {l : Loc} {nn m : ℤ} :
    (emp : HPred M) ⊢
        hoare (ptsto l (.int nn : Val)) (.faa (.val (.loc l)) (.val (.int m)))
          (fun w : Val => ⌜w = .int nn⌝ ∗ ptsto l (.int (nn + m) : Val)) E :=
  hoare_of_wp wp_faa

theorem hoare_cas {l : Loc} {v v1 v2 : Val} :
    (emp : HPred M) ⊢
        hoare (ptsto l v) (.cas (.val (.loc l)) (.val v1) (.val v2))
          (fun w : Val => ⌜w = .int (casRes v1 v)⌝ ∗ ptsto l (casNew v1 v2 v)) E :=
  hoare_of_wp wp_cas

theorem hoare_fork {P : HPred M} {e : Expr}
    (h : (emp : HPred M) ⊢ {{P}} e {{_w. Trueₕ}}) :
    (emp : HPred M) ⊢ {{P}} (.fork e) {{w. prop (w = .unit)}} @ E :=
  hoare_of_wp (entails_trans (entails_trans (wp_of_hoare h) (sepConj_emp_r_mpr))
    (entails_trans (sepConj_mono entails_refl (fun _ _ => rfl)) wp_fork))

theorem hoare_fork_bind {P Q : HPred M} {ef ek : Expr}
    {Qf : Val → HPred M}
    (hf : (emp : HPred M) ⊢ {{P}} ef {{_w. Trueₕ}})
    (hk : (emp : HPred M) ⊢ {{Q}} (Expr.subst0 ek (.val .unit)) {{w. Qf w}} @ E) :
    (emp : HPred M) ⊢ {{P ∗ Q}} (.letin (.fork ef) ek) {{w. Qf w}} @ E :=
  hoare_of_wp (entails_trans
    (entails_trans (sepConj_mono (wp_of_hoare hf) (wp_of_hoare hk))
      (wp_fork (Ψ := fun v => wp true E (Expr.subst0 ek (.val v)) Qf))) wp_bind)

theorem hoare_cas_ifz {P F : HPred M} {l : Loc} {v1 v2 : Val} {S : Val → HPred M}
    {eS eF : Expr} {Q : Val → HPred M}
    (hcas : (emp : HPred M) ⊢ {{P}} (.cas (.val (.loc l)) (.val v1) (.val v2))
      {{w. F ∗ (∃ₛ v, ⌜w = .int (casRes v1 v)⌝ ∗ S v)}} @ E)
    (hS : (emp : HPred M) ⊢ {{F ∗ S v1}} (Expr.subst0 eS (.val (.int 0))) {{w. Q w}} @ E)
    (hF : ∀ v, v ≠ v1 → (emp : HPred M) ⊢ {{F ∗ S v}} (Expr.subst0 eF (.val (.int 1))) {{w. Q w}} @ E) :
    (emp : HPred M) ⊢
      {{P}} (.letin (.cas (.val (.loc l)) (.val v1) (.val v2)) (.ifz (.var 0) eS eF))
        {{w. Q w}} @ E := by
  apply hoare_bind (h1 := hcas)
  intro w
  show (emp : HPred M) ⊢
      {{_}} (.ifz (.val w) (Expr.subst0 eS (.val w)) (Expr.subst0 eF (.val w))) {{w. Q w}} @ E
  grw [← hoare_pre sepStar_ex_l_mp]
  apply hoare_ex; intro v
  grw [← hoare_pre (entails_of_eq (show (F ∗ (⌜w = .int (casRes v1 v)⌝ ∗ S v)) =
    (⌜w = .int (casRes v1 v)⌝ ∗ (F ∗ S v)) from by sep_ac))]
  apply hoare_pure_sep_l; rintro rfl
  by_cases hv : v = v1
  · subst hv
    rw [casRes_succ]
    exact hoare_ifz_zero hS
  · rw [casRes_fail hv]
    exact hoare_ifz_nz one_ne_zero (hF v hv)

theorem hoare_beta_later {P Q : HPred M} {body : Expr} {v : Val} {Φ : Val → HPred M}
    (h : (emp : HPred M) ⊢ {{Q ∗ P}} (Expr.subst0 body (.val v)) {{w. Φ w}} @ E) :
    (emp : HPred M) ⊢ {{(▷ Q) ∗ P}} (.app (.val (.clos body)) (.val v)) {{w. Φ w}} @ E :=
  hoare_pure_later h

theorem hoare_rec_later {P Q : HPred M} {body : Expr} {v : Val} {Φ : Val → HPred M}
    (h : (emp : HPred M) ⊢ {{Q ∗ P}} (recUnfold body v) {{w. Φ w}} @ E) :
    (emp : HPred M) ⊢ {{(▷ Q) ∗ P}} (.app (.val (.recc body)) (.val v)) {{w. Φ w}} @ E := by
  have := recβ_redex body v
  exact hoare_pure_later h

theorem hoare_fix {A : Type} {Pf : A → HPred M} {arg : A → Val} {Φ : A → Val → HPred M}
    {body : Expr}
    (h : ∀ x, (emp : HPred M) ⊢
      {{(∀ₕ y. hoare (Pf y) (.app (.val (.recc body)) (.val (arg y))) (Φ y) E) ∗
        Pf x}}
      (recUnfold body (arg x)) {{v. Φ x v}} @ E) :
    ∀ x, (emp : HPred M) ⊢ {{Pf x}} (.app (.val (.recc body)) (.val (arg x))) {{v. Φ x v}} @ E := by
  apply hoare_loeb
  intro x
  exact hoare_rec_later (h x)

theorem hoare_rec_spec {body : Expr} {a : Val} {P : HPred M} {Φ : Val → HPred M}
    (h : (hoare P (.app (.val (.recc body)) (.val a)) Φ E ∗ P)
      ⊢ wp true E (recUnfold body a) Φ) :
    (emp : HPred M) ⊢ hoare P (.app (.val (.recc body)) (.val a)) Φ E := by
  have := recβ_redex body a
  apply HPred.goedel_loeb
  apply hoare_intro (loeb_ctx_boxed persistent_hoare.intro)
  apply wand_intro_r
  exact entails_trans (sepConj_mono HPred.and_elim_r entails_refl) (wp_pure_redex_later h)

end

end Indirection

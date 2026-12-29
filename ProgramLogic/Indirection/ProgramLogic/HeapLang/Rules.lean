import Indirection.ProgramLogic.Hoare
import Indirection.ProgramLogic.HeapLang.WpRules
import Indirection.ProgramLogic.HeapLang.Notation

open scoped Indirection.LangNotation SepNotation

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

export Wp (hoare_inv_alloc_l hoare_inv_alloc hoare_intro persistent_hoare hoare_elim hoare_persistent_ctx hoare_of_wp wp_of_hoare hoare_conseq hoare_frame hoare_pre hoare_post hoare_pre_except0 hoare_pre_later hoare_pre_strip_l hoare_pre_later_l hoare_ramified hoare_ramified_fupd hoare_pre_bupd hoare_post_fupd hoare_ex hoare_false hoare_absurd hoare_or hoare_pure_sep_l hoare_inv_open_l hoare_inv_open hoare_loeb_apply hoare_loeb hoare_pure_later hoare_step_fupd hoare_frame_step hoare_pure_step)

theorem hoare_bind_ctx {P : HPred M} {e : Expr} {F : Frame}
    {R : Val → HPred M} {Q : Val → HPred M}
    (h1 : ⊢ {{P}} e {{v. R v}} @ E)
    (h2 : ∀ v, ⊢ {{R v}} (F.fill (.val v)) {{w. Q w}} @ E) :
    ⊢ {{P}} (F.fill e) {{w. Q w}} @ E :=
  Wp.hoare_bind_ctx h1 h2

def Frame.fills (Fs : List Frame) (e : Expr) : Expr := Fs.foldr Frame.fill e

theorem hoare_bind_ctxs {P : HPred M} {e : Expr} {F : Frame} {Fs : List Frame}
    {R : Val → HPred M} {Q : Val → HPred M}
    (h1 : ⊢ {{P}} e {{v. R v}} @ E)
    (h2 : ∀ v, ⊢ {{R v}} (Frame.fills (F :: Fs) (.val v)) {{w. Q w}} @ E) :
    ⊢ {{P}} (Frame.fills (F :: Fs) e) {{w. Q w}} @ E :=
  Wp.hoare_bind_ctxs h1 h2

theorem hoare_val {v : Val} :
    ⊢ {{emp}} [e| ~v] {{w. ⌜w = v⌝}} @ E :=
  hoare_of_wp (Entails.trans (by xsimpl) (wp_val (Φ := fun w => ⌜w = v⌝)))

theorem hoare_bind {P : HPred M} {x : Binder} {e1 e2 : Expr}
    {R : Val → HPred M} {Q : Val → HPred M}
    (h1 : ⊢ {{P}} e1 {{v. R v}} @ E)
    (h2 : ∀ v, ⊢ {{R v}} (Expr.subst' x v e2) {{w. Q w}} @ E) :
    ⊢ {{P}} [e| let ~x = ~e1 in ~e2] {{w. Q w}} @ E :=
  hoare_of_wp (Entails.trans (wp_of_hoare h1)
    (Entails.trans (wp_mono (fun v => wp_of_hoare (h2 v))) wp_bind))

theorem hoare_rec {P : HPred M} {f x : Binder} {body : Expr} {v : Val}
    {Q : Val → HPred M}
    (h : ⊢ {{P}} (recUnfold f x body v) {{w. Q w}} @ E) :
    ⊢ {{P}} [e| ~[v| rec ~f ~x -> ~body] ~v] {{w. Q w}} @ E :=
  hoare_of_wp (Entails.trans (wp_of_hoare h) wp_rec)

theorem hoare_let {P : HPred M} {x : Binder} {v : Val} {e2 : Expr}
    {Q : Val → HPred M}
    (h : ⊢ {{P}} (Expr.subst' x v e2) {{w. Q w}} @ E) :
    ⊢ {{P}} [e| let ~x = ~v in ~e2] {{w. Q w}} @ E :=
  hoare_of_wp (Entails.trans (wp_of_hoare h) wp_let)

theorem hoare_ifz_zero {P : HPred M} {e1 e2 : Expr}
    {Q : Val → HPred M}
    (h : ⊢ {{P}} e1 {{w. Q w}} @ E) :
    ⊢ {{P}} [e| ifz 0 then ~e1 else ~e2] {{w. Q w}} @ E :=
  hoare_of_wp (Entails.trans (wp_of_hoare h) wp_ifz_zero)

theorem hoare_ifz_nz {P : HPred M} {m : ℤ} {e1 e2 : Expr}
    {Q : Val → HPred M} (hm : m ≠ 0)
    (h : ⊢ {{P}} e2 {{w. Q w}} @ E) :
    ⊢ {{P}} [e| ifz ~m then ~e1 else ~e2] {{w. Q w}} @ E :=
  hoare_of_wp (Entails.trans (wp_of_hoare h) (wp_ifz_nz hm))

theorem hoare_pure_val {e : Expr} {r : Val} [PureCtx e (.val r)] :
    ⊢ {{emp}} e {{w. ⌜w = r⌝}} @ E :=
  hoare_of_wp (Entails.trans (HPred.prop_intro rfl)
    (Entails.trans (wp_val (Φ := fun w => ⌜w = r⌝)) wp_pure_redex))

theorem hoare_recf {f x : Binder} {e : Expr} :
    ⊢ {{emp}} [e| rec ~f ~x -> ~e] {{w. ⌜w = [v| rec ~f ~x -> ~e]⌝}} @ E :=
  hoare_pure_val

theorem hoare_add {m p : ℤ} :
    ⊢ {{emp}} [e| ~m + ~p] {{w. ⌜w = .int (m + p)⌝}} @ E :=
  hoare_pure_val

theorem hoare_mul {m p : ℤ} :
    ⊢ {{emp}} [e| ~m * ~p] {{w. ⌜w = .int (m * p)⌝}} @ E :=
  hoare_pure_val

theorem hoare_le {m p : ℤ} :
    ⊢ {{emp}} [e| ~m ≤ ~p] {{w. ⌜w = .int (if m ≤ p then 0 else 1)⌝}} @ E :=
  hoare_pure_val

theorem hoare_eq {m p : ℤ} :
    ⊢ {{emp}} [e| ~m = ~p] {{w. ⌜w = .int (if m = p then 0 else 1)⌝}} @ E :=
  hoare_pure_val

theorem hoare_pair {v1 v2 : Val} :
    ⊢ {{emp}} [e| (~v1, ~v2)] {{w. ⌜w = [v| (~v1, ~v2)]⌝}} @ E :=
  hoare_pure_val

theorem hoare_fst {v1 v2 : Val} :
    ⊢ {{emp}} [e| fst ~[v| (~v1, ~v2)]] {{w. ⌜w = v1⌝}} @ E :=
  hoare_pure_val

theorem hoare_snd {v1 v2 : Val} :
    ⊢ {{emp}} [e| snd ~[v| (~v1, ~v2)]] {{w. ⌜w = v2⌝}} @ E :=
  hoare_pure_val

theorem hoare_inj1 {v : Val} :
    ⊢ {{emp}} [e| inl ~v] {{w. ⌜w = [v| inl ~v]⌝}} @ E :=
  hoare_pure_val

theorem hoare_inj2 {v : Val} :
    ⊢ {{emp}} [e| inr ~v] {{w. ⌜w = [v| inr ~v]⌝}} @ E :=
  hoare_pure_val

theorem hoare_case_inl {P : HPred M} {v : Val} {x1 x2 : Binder} {e1 e2 : Expr}
    {Q : Val → HPred M}
    (h : ⊢ {{P}} (Expr.subst' x1 v e1) {{w. Q w}} @ E) :
    ⊢ {{P}} [e| match ~[v| inl ~v] with | inl ~x1 -> ~e1 | inr ~x2 -> ~e2] {{w. Q w}} @ E :=
  hoare_of_wp (Entails.trans (wp_of_hoare h) wp_case_inl)

theorem hoare_case_inr {P : HPred M} {v : Val} {x1 x2 : Binder} {e1 e2 : Expr}
    {Q : Val → HPred M}
    (h : ⊢ {{P}} (Expr.subst' x2 v e2) {{w. Q w}} @ E) :
    ⊢ {{P}} [e| match ~[v| inr ~v] with | inl ~x1 -> ~e1 | inr ~x2 -> ~e2] {{w. Q w}} @ E :=
  hoare_of_wp (Entails.trans (wp_of_hoare h) wp_case_inr)

theorem hoare_ref {v : Val} :
    ⊢ {{emp}} [e| ref ~v] {{w. ∃ₛ l, ⌜w = .loc l⌝ ∗ l ↦ᵥ v}} @ E :=
  hoare_of_wp wp_ref

theorem hoare_load {l : Loc} {v : Val} :
    ⊢ {{l ↦ᵥ v}} [e| !~l] {{w. ⌜w = v⌝ ∗ l ↦ᵥ v}} @ E :=
  hoare_of_wp wp_load

theorem hoare_store {l : Loc} {v0 w : Val} :
    ⊢ {{l ↦ᵥ v0}} [e| ~l := ~w] {{r. ⌜r = .unit⌝ ∗ l ↦ᵥ w}} @ E :=
  hoare_of_wp wp_store

theorem hoare_faa {l : Loc} {nn m : ℤ} :
    ⊢ {{l ↦ᵥ .int nn}} [e| FAA(~l, ~m)] {{w. ⌜w = .int nn⌝ ∗ l ↦ᵥ .int (nn + m)}} @ E :=
  hoare_of_wp wp_faa

theorem hoare_cas {l : Loc} {v v1 v2 : Val} :
    ⊢ {{l ↦ᵥ v}} [e| CAS(~l, ~v1, ~v2)]
      {{w. ⌜w = .int (casRes v1 v)⌝ ∗ l ↦ᵥ casNew v1 v2 v}} @ E :=
  hoare_of_wp wp_cas

theorem hoare_fork {P : HPred M} {e : Expr}
    (h : ⊢ {{P}} e {{_w. Trueₕ}}) :
    ⊢ {{P}} [e| fork ~e] {{w. prop (w = .unit)}} @ E :=
  hoare_of_wp (Entails.trans (Entails.trans (wp_of_hoare h) (sepConj_emp_r_mpr))
    (Entails.trans (sepConj_mono entails_refl (fun _ _ => rfl)) wp_fork))

theorem hoare_fork_bind {P Q : HPred M} {x : Binder} {ef ek : Expr}
    {Qf : Val → HPred M}
    (hf : ⊢ {{P}} ef {{_w. Trueₕ}})
    (hk : ⊢ {{Q}} (Expr.subst' x .unit ek) {{w. Qf w}} @ E) :
    ⊢ {{P ∗ Q}} [e| let ~x = fork ~ef in ~ek] {{w. Qf w}} @ E :=
  hoare_of_wp (Entails.trans
    (Entails.trans (sepConj_mono (wp_of_hoare hf) (wp_of_hoare hk))
      (wp_fork (Ψ := fun v => wp true E (Expr.subst' x v ek) Qf))) wp_bind)

theorem hoare_cas_ifz {P F : HPred M} {l : Loc} {v1 v2 : Val} {S : Val → HPred M}
    {x : String} {eS eF : Expr} {Q : Val → HPred M}
    (hcas : ⊢ {{P}} [e| CAS(~l, ~v1, ~v2)]
      {{w. F ∗ (∃ₛ v, ⌜w = .int (casRes v1 v)⌝ ∗ S v)}} @ E)
    (hS : ⊢ {{F ∗ S v1}} (Expr.subst x (.int 0) eS) {{w. Q w}} @ E)
    (hF : ∀ v, v ≠ v1 → ⊢ {{F ∗ S v}} (Expr.subst x (.int 1) eF) {{w. Q w}} @ E) :
    ⊢ {{P}} [e| let ~(.named x : Binder) = CAS(~l, ~v1, ~v2) in ifz ~(.var x : Expr) then ~eS else ~eF]
        {{w. Q w}} @ E := by
  apply hoare_bind (h1 := hcas)
  intro w
  simp only [Expr.subst', Expr.subst, ↓reduceIte]
  grw [← hoare_pre (entails_of_eq sepConj_ex_l)]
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

theorem hoare_rec_later {P Q : HPred M} {f x : Binder} {body : Expr} {v : Val}
    {Φ : Val → HPred M}
    (h : ⊢ {{Q ∗ P}} (recUnfold f x body v) {{w. Φ w}} @ E) :
    ⊢ {{(▷ Q) ∗ P}} [e| ~[v| rec ~f ~x -> ~body] ~v] {{w. Φ w}} @ E := by
  have := beta_redex f x body v
  exact hoare_pure_later h

theorem hoare_fix {A : Type} {Pf : A → HPred M} {arg : A → Val} {Φ : A → Val → HPred M}
    {f y : Binder} {body : Expr}
    (h : ∀ x, ⊢ {{(∀ₛ z, hoare (Pf z) [e| ~[v| rec ~f ~y -> ~body] ~(arg z)] (Φ z) E) ∗
        Pf x}}
      (recUnfold f y body (arg x)) {{v. Φ x v}} @ E) :
    ∀ x, ⊢ {{Pf x}} [e| ~[v| rec ~f ~y -> ~body] ~(arg x)] {{v. Φ x v}} @ E := by
  apply hoare_loeb
  intro x
  exact hoare_rec_later (h x)

theorem hoare_rec_spec {f x : Binder} {body : Expr} {a : Val} {P : HPred M} {Φ : Val → HPred M}
    (h : (hoare P [e| ~[v| rec ~f ~x -> ~body] ~a] Φ E ∗ P)
      ⊢ wp true E (recUnfold f x body a) Φ) :
    ⊢ hoare P [e| ~[v| rec ~f ~x -> ~body] ~a] Φ E := by
  have := beta_redex f x body a
  apply HPred.goedel_loeb
  apply hoare_intro (loeb_ctx_boxed persistent_hoare.intro)
  apply wand_intro_r
  exact Entails.trans (sepConj_mono HPred.and_elim_r entails_refl) (wp_pure_redex_later h)

end

end Indirection

import Indirection.ProgramLogic.HeapLang.Rules
import Indirection.ProgramLogic.HeapLang.Tactics

set_option pp.fieldNotation false

open scoped Classical
open scoped SepLogic
open scoped Indirection.LangNotation SepNotation

/-! # Landin's knot via an invariant + Löb induction (Lecture notes on Iris, §9) -/

namespace Indirection
open Generic

variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

abbrev myrecBody (f : Val) (l : Loc) : Expr :=
  letₑ "g" := !l in ↑f @ₑ #"g" @ₑ #"x"

def myrec (f : Val) : Expr :=
  letₑ "r" := refₑ ↑(λᵥ "x", #"x") in
  #"r" ← (λₑ "x", letₑ "g" := !(#"r") in ↑f @ₑ #"g" @ₑ #"x") ;;
  !(#"r")

def myrecInv (f : Val) (l : Loc) : HPred M :=
  l ↦ᵥ (λᵥ "x", myrecBody f l)

instance timeless_myrecInv {f : Val} {l : Loc} :
    Timeless (myrecInv f l : HPred M) := by
  rw [myrecInv]; infer_instance

theorem myrecInv_load_spec {f : Val} {l ι : Loc} :
    (emp : HPred M) ⊢
      {{inv ι (myrecInv f l)}} (!l) {{w. ⌜w = (λᵥ "x", myrecBody f l)⌝}} := by
  grw [← hoare_inv_open (Mask.mem_top _)]
  rw [myrecInv]
  grw [← hoare_pre_later]
  hoare_frame hoare_load
  intro w
  grw [← HPred.later_intro]; xsimpl

theorem hoare_myrec {A : Type} (f : Val)
    (P : A → HPred M) (arg : A → Val) (Φ : A → Val → HPred M)
    (hf : ∀ g : Val,
      ((∀ₕ y. hoare (P y) (↑g @ₑ ↑(arg y)) (Φ y) ⊤) : HPred M) ⊢
        ∀ₕ y. hoare (P y) (↑f @ₑ ↑g @ₑ ↑(arg y)) (Φ y) ⊤) :
    ∀ y, (emp : HPred M) ⊢
      {{P y}} (letₑ "h" := myrec f in #"h" @ₑ ↑(arg y)) {{v. Φ y v}} := by
  intro y
  rw [myrec]
  apply hoare_bind (R := fun w =>
    (∀ₕ z. hoare (P z) (↑w @ₑ ↑(arg z)) (Φ z) ⊤) ∗ P y)
  · apply hoare_bind
    · hoare_frame hoare_ref
      intro v; rfl
    intro w; norm_subst
    rw [sepStar_ex_r]
    apply hoare_ex; intro l
    sl_perm ⌜w = (↑l : Val)⌝ ∗ ((l ↦ᵥ (λᵥ "x", #"x") : HPred M) ∗ P y)
    apply hoare_pure_sep_l; intro rfl
    hoare_pure
    apply hoare_bind
    · hoare_frame hoare_store
      intro v; rfl
    intro w; norm_subst
    rw [← myrecBody, ← myrecInv]
    sl_perm ⌜w = (unitᵥ : Val)⌝ ∗ (myrecInv f l ∗ P y)
    apply hoare_pure_sep_l; intro rfl
    grw [← hoare_pre (sepStar_mono HPred.later_intro entails_refl)]
    apply hoare_inv_alloc_l; intro ι
    have habs : ((∀ₕ z. hoare (inv ι (myrecInv f l) ∗ P z)
          (↑(λᵥ "x", myrecBody f l) @ₑ ↑(arg z)) (Φ z) ⊤)
        ∗ inv ι (myrecInv f l) : HPred M) ⊢
          ∀ₕ z. hoare (P z) (↑(λᵥ "x", myrecBody f l) @ₑ ↑(arg z)) (Φ z) ⊤ := by
      apply HPred.all_intro; intro z
      grw [← hoare_persistent_ctx ownInv_persistently]
      grw [HPred.all_elim z]
      xsimpl
    have hcall : ∀ z, (emp : HPred M) ⊢
        {{inv ι (myrecInv f l) ∗ P z}}
          (↑(λᵥ "x", myrecBody f l) @ₑ ↑(arg z))
        {{v. Φ z v}} := by
      apply hoare_loeb
      intro x
      apply hoare_rec_later; norm_subst
      nth_grw 2 [ownInv_dup]
      apply hoare_bind
      · hoare_frame (myrecInv_load_spec (f := f) (l := l) (ι := ι))
        intro v; rfl
      intro w; norm_subst
      apply hoare_pure_sep_l; intro rfl
      rw [SepLogic.star_emp_r]
      sl_perm ((∀ₕ z. hoare (inv ι (myrecInv f l) ∗ P z)
          (↑(λᵥ "x", myrecBody f l) @ₑ ↑(arg z)) (Φ z) ⊤)
        ∗ inv ι (myrecInv f l)) ∗ P x
      grw [habs]
      grw [hf (λᵥ "x", myrecBody f l)]
      exact hoare_loeb_apply x
    have hfam : (inv ι (myrecInv f l) : HPred M) ⊢
        ∀ₕ z. hoare (P z) (↑(λᵥ "x", myrecBody f l) @ₑ ↑(arg z)) (Φ z) ⊤ := by
      apply HPred.all_intro; intro z
      grw [← hoare_persistent_ctx ownInv_persistently, ← hcall z]
      xsimpl
    grw [ownInv_dup]
    hoare_frame (myrecInv_load_spec (f := f) (l := l) (ι := ι))
    intro w
    apply sepConj_pure_elim_l; intro rfl
    grw [hfam]; xsimpl
  · intro w; norm_subst
    exact hoare_loeb_apply (Pf := P) (ef := fun z => ↑w @ₑ ↑(arg z)) y

def Ffac : Val :=
  λᵥ "g", λₑ "n", ifz #"n" then 1 else
    letₑ "m" := #"n" +ₑ (-1 : ℤ) in letₑ "r" := #"g" @ₑ #"m" in #"n" *ₑ #"r"

def facProg (n : ℕ) : Expr := letₑ "h" := myrec Ffac in #"h" @ₑ ↑(n : ℤ)

theorem hoare_of_loeb {A : Type} {Pf : A → HPred M} {ef : A → Expr}
    {Φ : A → Val → HPred M} {P : HPred M} {e : Expr} {Q : Val → HPred M}
    (h : (emp : HPred M) ⊢ {{(∀ₕ y. hoare (Pf y) (ef y) (Φ y)) ∗ P}} e {{v. Q v}}) :
    ((∀ₕ y. hoare (Pf y) (ef y) (Φ y)) : HPred M) ⊢ {{P}} e {{v. Q v}} := by
  have hpers : ((∀ₕ y. hoare (Pf y) (ef y) (Φ y)) : HPred M) ⊢
      □ (∀ₕ y. hoare (Pf y) (ef y) (Φ y)) :=
    HPred.all_intro (fun y => (HPred.all_elim y).trans persistent_hoare.intro)
  exact hoare_intro hpers (wand_intro_r (wp_of_hoare h))

theorem fac_spec (n : ℕ) :
    (emp : HPred M) ⊢
      {{emp}} (facProg n) {{v. prop (v = .int (n.factorial : ℕ))}} := by
  rw [facProg]
  apply hoare_myrec (A := ℕ) Ffac (fun _ => emp)
    (fun m => (.int (m : ℤ) : Val))
    (fun m v => prop (v = .int (m.factorial : ℕ)))
  intro g
  apply HPred.all_intro; intro m
  apply hoare_of_loeb
  rw [Ffac]
  hoare_pures
  by_cases hm : m = 0
  · subst hm
    apply hoare_ifz_zero
    hoare_frame hoare_val; intro w; apply sepConj_pure_elim_l; intro rfl
    exact HPred.prop_intro rfl
  · apply hoare_ifz_nz (by exact_mod_cast hm)
    hoare_pure
    rw [show (m : ℤ) + (-1) = ((m - 1 : ℕ) : ℤ) from by omega]
    hoare_pure; norm_subst
    apply hoare_bind (h1 := hoare_loeb_apply (m - 1)); intro w; norm_subst
    grw [← hoare_pre (Persistent.dup persistent_prop)]
    apply hoare_pure_sep_l; intro rfl
    hoare_pure
    rw [show (m : ℤ) * (Nat.factorial (m - 1) : ℤ)
      = ((Nat.factorial m) : ℤ) from by
        push_cast [← Nat.mul_factorial_pred hm]; ring]
    hoare_frame hoare_val; intro w; apply sepConj_pure_elim_l; intro rfl
    exact HPred.prop_intro rfl

end Indirection

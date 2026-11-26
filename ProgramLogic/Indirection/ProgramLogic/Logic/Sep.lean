module

public import Indirection.Base.Agree
import Sep.SepLogic
import Sep.Xsimpl.Core
import Sep.GrwSepLogic
public import Sep.Reordering

public section

/-! # `HPred` as a separation logic

SepLogic and AffineSepLogic instances for HPred, and some Timeless instances. -/

namespace Indirection

open Generic
open scoped Concrete

universe u v

section
variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

instance (priority := low) instSepLogicHPred : SepLogic.{0, v} (HPred M) where
  star := sepConj
  emp := empSep
  spure P := ⌜P⌝
  ex := HPred.ex
  wand := wand
  Entails := entails
  star_comm := fun _ _ => sepConj_comm
  star_assoc := fun _ _ _ => sepConj_assoc
  star_emp_l := fun _ => sepConj_emp_l
  star_emp_r := fun _ => sepConj_emp_r
  star_ex := fun _ _ => sepConj_ex_r
  entails_refl := fun _ => entails_refl
  entails_trans := entails_trans
  entails_antisym := entails_antisym
  frame_r := sepConj_mono_r
  frame_l := sepConj_mono_l
  ex_l := HPred.ex_elim
  ex_r := fun {_} x {_ _} h => h.trans (HPred.ex_intro x)
  pure_l := sepConj_pure_elim_l
  pure_r := sepConj_pure_intro_l
  wand_cancel := fun _ _ => wand_elim_r
  wand_intro := wand_intro_r
  wand_curry := fun _ _ _ => wand_curry

instance instSepLogicHPredType : SepLogic.{0, 1} (HPred M) := instSepLogicHPred

instance (priority := low) instAffineSepLogicHPred : AffineSepLogic.{0, v} (HPred M) where
  toSepLogic := instSepLogicHPred
  entails_emp := fun _ _ _ => trivial

instance instAffineSepLogicHPredType : AffineSepLogic.{0, 1} (HPred M) :=
  instAffineSepLogicHPred

instance timeless_sepPure {φ : Prop} : Timeless (SepLogic.spure φ : HPred M) :=
  timeless_prop

instance timeless_sepEmp : Timeless (SepLogic.emp : HPred M) := timeless_emp

instance timeless_sepStar {P1 P2 : HPred M} [Timeless P1] [Timeless P2] :
    Timeless (SepLogic.star P1 P2) := timeless_sep

instance timeless_sepEx {α : Type} [Inhabited α] {f : α → HPred M} [∀ x, Timeless (f x)] :
    Timeless (SepLogic.ex f) := timeless_ex

end

/-! # General tactic support -/

/-! ## Rewriting -/

open scoped SepLogic

section
variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

@[gcongr]
theorem entails_imp_entails {P1 P1' P2 P2' : HPred M} (h1 : P1' ⊢ P1) (h2 : P2 ⊢ P2') :
    (P1 ⊢ P2) → (P1' ⊢ P2') :=
  fun h => entails_trans h1 (entails_trans h h2)

attribute [gcongr] sepConj_mono bupd_mono persistently_mono
attribute [gcongr] HPred.later_mono HPred.diamond_mono HPred.or_mono
  HPred.and_mono
attribute [gcongr] HPred.ex_mono HPred.all_mono
attribute [gcongr] wand_mono
attribute [gcongr] HPred.impl_mono

@[gcongr]
theorem sepStar_mono {P P' Q Q' : HPred M} (h₁ : P ⊢ Q) (h₂ : P' ⊢ Q') :
    SepLogic.star P P' ⊢ SepLogic.star Q Q' :=
  sepConj_mono h₁ h₂

theorem sepStar_or_l {P Q R : HPred M} :
    SepLogic.star P (Q ∨ₕ R) = (SepLogic.star P Q ∨ₕ SepLogic.star P R) :=
  sepConj_or_l

theorem sepStar_or_r {P Q R : HPred M} :
    SepLogic.star (P ∨ₕ Q) R = (SepLogic.star P R ∨ₕ SepLogic.star Q R) :=
  sepConj_or_r

@[gcongr]
theorem sepWand_mono {P P' Q Q' : HPred M} (h₁ : Q ⊢ P) (h₂ : P' ⊢ Q') :
    SepLogic.wand P P' ⊢ SepLogic.wand Q Q' :=
  wand_mono h₁ h₂

@[gcongr]
theorem sepEx_mono {A : Type} {f g : A → HPred M} (h : ∀ x, f x ⊢ g x) :
    SepLogic.ex f ⊢ SepLogic.ex g :=
  HPred.ex_mono h

/-! ## Restate some base rules using SepLogic class notation so it can match syntactically. -/

theorem sepStar_all_l {α : Type} {P : HPred M} {f : α → HPred M} :
    SepLogic.star P (∀ₕ x. f x) ⊢ ∀ₕ x. SepLogic.star P (f x) :=
  sepConj_all_l

theorem sepStar_ex_l_mp {α : Type} {P : HPred M} {f : α → HPred M} :
    SepLogic.star P (SepLogic.ex f) ⊢ SepLogic.ex (fun x => SepLogic.star P (f x)) :=
  entails_of_eq sepConj_ex_l

theorem sepStar_ex_l {α : Type} {P : HPred M} {f : α → HPred M} :
    SepLogic.star P (SepLogic.ex f) = SepLogic.ex (fun x => SepLogic.star P (f x)) :=
  sepConj_ex_l

theorem sepStar_ex_r {α : Type} {f : α → HPred M} {P : HPred M} :
    SepLogic.star (SepLogic.ex f) P = SepLogic.ex (fun x => SepLogic.star (f x) P) :=
  sepConj_ex_r

theorem sepStar_wand_l {P Q R : HPred M} :
    SepLogic.star P (SepLogic.wand Q R) ⊢ SepLogic.wand Q (SepLogic.star P R) :=
  sepConj_wand_l

theorem sepStar_wand_elim_r {P Q : HPred M} :
    SepLogic.star P (SepLogic.wand P Q) ⊢ Q :=
  wand_elim_r

theorem sepStar_wand_elim_l {P Q : HPred M} :
    SepLogic.star (SepLogic.wand P Q) P ⊢ Q :=
  wand_elim_l

theorem sepStar_bupd_frame_l {P Q : HPred M} :
    SepLogic.star P (|==> Q) ⊢ |==> (SepLogic.star P Q) :=
  bupd_frame_l

theorem sepStar_impl_frame_pure {P : Prop} {Q Y : HPred M} :
    SepLogic.star Q (prop P →ₕ Y) ⊢ (prop P →ₕ SepLogic.star Q Y) :=
  HPred.impl_frame_pure

theorem sepStar_or_later_frame {P : Prop} {Q Y : HPred M} :
    SepLogic.star Q ((prop P ∨ₕ ▷ Falseₕ) ∧ₕ Y) ⊢ ((prop P ∨ₕ ▷ Falseₕ) ∧ₕ SepLogic.star Q Y) :=
  HPred.or_later_frame

theorem sepStar_bupd_frame_r {P Q : HPred M} :
    SepLogic.star (|==> P) Q ⊢ |==> (SepLogic.star P Q) :=
  bupd_frame_r

theorem later_sepStar_mpr {P Q : HPred M} :
    SepLogic.star (▷ P) (▷ Q) ⊢ ▷ (SepLogic.star P Q) :=
  later_sepConj_mpr

theorem sepEx_intro {α : Type} {f : α → HPred M} (x : α) : f x ⊢ SepLogic.ex f :=
  HPred.ex_intro x

theorem diamond_sepStar {P Q : HPred M} :
    SepLogic.star (◇ P) (◇ Q) ⊢ ◇ (SepLogic.star P Q) :=
  diamond_sepConj

theorem sepStar_emp_r_mpr {P : HPred M} : P ⊢ SepLogic.star P SepLogic.emp :=
  sepConj_emp_r_mpr

end

section
variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

/-! ## Folding lemmas -/

namespace Xsimpl

@[xsimpl_fold] theorem fold_sepConj (P1 P2 : Generic.HPred M) :
    sepConj P1 P2 = SepLogic.star P1 P2 := rfl

@[xsimpl_fold] theorem fold_empSep :
    (empSep : Generic.HPred M) = SepLogic.emp := rfl

@[xsimpl_fold] theorem fold_pure (P : Prop) :
    (prop P : Generic.HPred M) = SepLogic.spure P := rfl

@[xsimpl_fold] theorem fold_ex {A : Sort _} (f : A → Generic.HPred M) :
    HPred.ex f = SepLogic.ex f := rfl

@[xsimpl_fold] theorem fold_wand (P1 P2 : Generic.HPred M) :
    wand P1 P2 = SepLogic.wand P1 P2 := rfl

@[xsimpl_fold] theorem fold_entails (P1 P2 : Generic.HPred M) :
    entails P1 P2 = SepLogic.Entails P1 P2 := rfl

@[xsimpl_unfold_class] theorem unfold_star (P1 P2 : Generic.HPred M) :
    SepLogic.star P1 P2 = sepConj P1 P2 := rfl

@[xsimpl_unfold_class] theorem unfold_emp :
    (SepLogic.emp : Generic.HPred M) = empSep := rfl

@[xsimpl_unfold_class] theorem unfold_spure (P : Prop) :
    (SepLogic.spure P : Generic.HPred M) = prop P := rfl

@[xsimpl_unfold_class] theorem unfold_ex {A : Sort _} (f : A → Generic.HPred M) :
    SepLogic.ex f = HPred.ex f := rfl

@[xsimpl_unfold_class] theorem unfold_wand (P1 P2 : Generic.HPred M) :
    SepLogic.wand P1 P2 = wand P1 P2 := rfl

@[xsimpl_unfold_class] theorem unfold_entails (P1 P2 : Generic.HPred M) :
    SepLogic.Entails P1 P2 = entails P1 P2 := rfl

end Xsimpl

end

/-! ## ac_rfl support -/

macro "sep_ac" : tactic =>
  `(tactic| ((try simp only [Indirection.Xsimpl.fold_sepConj]) <;> ac_rfl))

end Indirection

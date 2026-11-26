module

public import Indirection.ProgramLogic.Logic.GHeapWorld
import Sep.FrameInference
import all Sep.Xsimpl.Core

public section

/-! # xsimpl and HPred -/

namespace Indirection

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

section PrototypeNotation
open scoped SepLogic

example {P : HPred M} : P ∗ emp ⊢ P := by xsimpl

example {P : HPred M} : emp ∗ P ⊢ P := by xsimpl

example {P1 P2 : HPred M} : P1 ∗ emp ∗ P2 ⊢ P1 ∗ P2 := by xsimpl

example {P : HPred M} : P ⊢ P ∗ emp := by xsimpl

example {P : HPred M} : P ⊢ emp ∗ P := by xsimpl

example {Q : Prop} {P1 P2 : HPred M} : P1 ∗ ⌜Q⌝ ∗ P2 ⊢ ⌜Q⌝ ∗ P1 ∗ P2 := by xsimpl

example {A : Type} {f : A → HPred M} {P1 P2 : HPred M} :
    P1 ∗ (∃ₛ x, f x) ∗ P2 ⊢ ∃ₛ x, P1 ∗ f x ∗ P2 := by xsimpl

example {Q : Prop} {P : HPred M} : ⌜Q⌝ ∗ P ⊢ P := by xsimpl

example {Q : Prop} {P : HPred M} : P ∗ ⌜Q⌝ ⊢ P := by xsimpl

example {Q : Prop} (_hq : Q) : (⌜Q⌝ : HPred M) ⊢ ⌜Q⌝ := by xsimpl

example {Q : Prop} (_hq : Q) : (⌜Q⌝ ∗ ⌜Q⌝ : HPred M) ⊢ ⌜Q⌝ := by xsimpl

example {Q : Prop} {P1 P2 : HPred M} (h : Q → P1 ⊢ P2) : ⌜Q⌝ ∗ P1 ⊢ P2 :=
  sepConj_pure_elim_l h

example {A : Type} {f : A → HPred M} : (∃ₛ x, f x) ⊢ ∃ₛ x, f x := by xsimpl

example {A : Type} {f : A → HPred M} {P : HPred M} :
    (∃ₛ x, f x) ∗ P ⊢ ∃ₛ x, f x ∗ P := by xsimpl

example {A B : Type} {f : A → B → HPred M} {P : HPred M} :
    (∃ₛ x y, f x y) ∗ P ⊢ ∃ₛ x y, f x y ∗ P := by xsimpl

example {A : Type} {a : A} {f : A → HPred M} {P : HPred M} :
    f a ∗ P ⊢ ∃ₛ x, f x ∗ P := by xsimpl

example {A : Type} {a : A} {f : A → HPred M} : f a ⊢ ∃ₛ x, f x := by xsimpl

example {A B : Type} {a : A} {b : B} {f : A → B → HPred M} :
    f a b ⊢ ∃ₛ x y, f x y := by xsimpl

example {Q : Prop} {P : HPred M} (_hq : Q) : P ⊢ ⌜Q⌝ ∗ P :=
  sepConj_pure_intro_l _hq entails_refl

example {P1 P2 : HPred M} : P1 ∗ P2 ⊢ P2 ∗ P1 := by xsimpl

example {P1 P2 P3 : HPred M} : P1 ∗ P2 ∗ P3 ⊢ P2 ∗ P3 ∗ P1 := by xsimpl

example {P1 P2 P3 P4 P5 : HPred M} :
    (P5 ∗ P4 ∗ P3 ∗ P2 ∗ P1) ⊢ (P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5) := by xsimpl

example {P : HPred M} : P ∗ P ∗ P ⊢ P ∗ P ∗ P := by xsimpl

example {P1 P2 P3 P4 : HPred M} :
    ((P1 ∗ P2) ∗ P3) ∗ P4 ⊢ P1 ∗ (P2 ∗ (P3 ∗ P4)) := by xsimpl

example {P1 P2 : HPred M} : P1 ∗ (P1 -∗ P2) ⊢ P2 := by xsimpl

example {P1 P2 P3 : HPred M} : P1 ∗ (P1 -∗ P2) ∗ P3 ⊢ P2 ∗ P3 := by xsimpl

example {P1 P2 P3 : HPred M} : (P1 ∗ P2) ∗ ((P1 ∗ P2) -∗ P3) ⊢ P3 := by xsimpl

example {P1 P2 P3 : HPred M} : P1 ∗ (P1 -∗ P2) ∗ (P2 -∗ P3) ⊢ P3 := by xsimpl

example {P1 P2 P3 : HPred M} : P1 ∗ (P1 -∗ (P2 ∗ P3)) ⊢ P3 ∗ P2 := by xsimpl

example {P1 P2 P3 : HPred M} : P1 ∗ P2 ∗ P3 ⊢ P3 ∗ P1 := by xsimpl

example {P1 P2 P3 P4 : HPred M} (h : P1 ∗ P3 ⊢ P4) : P1 ∗ P2 ∗ P3 ⊢ P2 ∗ P4 := by
  xsimpl

example {P1 P2 P3 P4 : HPred M} : ((P1 ∗ P2) ∗ P3) ∗ P4 ⊢ P1 ∗ P3 := by xsimpl

example {P1 P2 P3 : HPred M} (h : (emp : HPred M) ⊢ P3) : P1 ∗ P2 ⊢ P2 ∗ (P3 ∗ P1) := by xsimpl

example {P1 P2 P3 P4 : HPred M} (h : P2 ∗ P3 ⊢ P4) :
    P1 ∗ P3 ∗ (P1 -∗ P2) ⊢ P4 := by xsimpl

example {P1 P2 : HPred M} : P1 ∗ P2 ⊢ P1 := by xsimpl

example {P1 P2 P3 : HPred M} : P1 ∗ P2 ∗ P3 ⊢ P2 := by xsimpl

example {P : HPred M} : P ⊢ emp := by xsimpl

example : (emp : HPred M) ⊢ emp := by xsimpl

/--
error: unsolved goals
M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : RAFunctor M
P : HPred M
⊢ P ⊢ Trueₕ
-/
#guard_msgs in
example {P : HPred M} : P ⊢ Trueₕ := by xsimpl

/--
error: unsolved goals
case a
M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : RAFunctor M
P1 P2 : HPred M
⊢ P1 ⊢ Trueₕ
-/
#guard_msgs in
example {P1 P2 : HPred M} : P1 ∗ P2 ⊢ Trueₕ ∗ P2 := by xsimpl

example {P1 P2 P3 : HPred M} : P1 ∗ P2 ∗ P3 ⊢ P3 ∗ P1 := by xsimpl

example {Q : Prop} {P : HPred M} : ⌜Q⌝ ∗ P ⊢ P := by xsimpl

example {Q : Prop} {P : HPred M} (_hq : Q) : ⌜Q⌝ ∗ P ⊢ P ∗ ⌜Q⌝ := by xsimpl

example {A : Type} {a : A} {f : A → HPred M} {P : HPred M} : f a ∗ P ⊢ ∃ₛ x, f x := by xsimpl

example {P1 P2 P3 : HPred M} (h : P1 ⊢ P3) : P1 ∗ P2 ⊢ P2 ∗ P3 := by xsimpl

example {P1 P2 : HPred M} : P1 ∗ P2 ⊢ P1 := by xsimpl_granular_frames

example {P1 P2 P3 : HPred M} : P1 ∗ P2 ∗ P3 ⊢ P1 := by xsimpl_granular_frames

example {P1 : HPred M} : ∃ F, P1 ⊢ P1 ∗ F := by
  apply Exists.intro
  xsimpl_granular_frames

example {P1 P2 : HPred M} : ∃ F, (P1 ∗ P2 ⊢ P1 ∗ F) ∧ (F ⊢ P2) := by
  apply Exists.intro
  refine ⟨by xsimpl_granular_frames, by xsimpl⟩

example {P1 P2 P3 : HPred M} : ∃ F, (P1 ∗ P2 ∗ P3 ⊢ P1 ∗ F) ∧ (F ⊢ P3 ∗ P2) := by
  apply Exists.intro
  refine ⟨by xsimpl_granular_frames, by xsimpl⟩

example {Q : Prop} {P1 : HPred M} : ∃ F, (P1 ∗ ⌜Q⌝ ⊢ P1 ∗ F) ∧ (Q → F ⊢ ⌜Q⌝) := by
  apply Exists.intro
  refine ⟨by xsimpl_granular_frames, fun hq => by xsimpl⟩

end PrototypeNotation

section ClassNotation
open scoped SepLogic

example {P : HPred M} :
    SepLogic.Entails (SepLogic.star P SepLogic.emp) P := by xsimpl

example {P1 P2 P3 : HPred M} :
    SepLogic.Entails (SepLogic.star P1 (SepLogic.star P2 P3))
      (SepLogic.star P3 (SepLogic.star P2 P1)) := by xsimpl

example {P1 P2 : HPred M} :
    SepLogic.Entails (SepLogic.star P1 (SepLogic.wand P1 P2)) P2 := by xsimpl

example {A : Type} {a : A} {f : A → HPred M} :
    SepLogic.Entails (f a) (∃ₛ x, f x) := by xsimpl

example {Q : Prop} {P : HPred M} :
    SepLogic.Entails (SepLogic.star (SepLogic.spure Q) P) P := by xsimpl

example {Q : Prop} {P : HPred M} (_hq : Q) :
    SepLogic.Entails P (SepLogic.star (SepLogic.spure Q) P) :=
  sepConj_pure_intro_l _hq entails_refl

example {A : Type} {a : A} {f : A → HPred M} :
    SepLogic.Entails (f a) (SepLogic.ex f) := by xsimpl

example {A : Type} {f : A → HPred M} {P : HPred M} :
    SepLogic.Entails (SepLogic.star (SepLogic.ex f) P)
      (SepLogic.ex fun x => SepLogic.star (f x) P) := by xsimpl

example {P : HPred M} : SepLogic.Entails (P ∗ (emp : HPred M)) P := by xsimpl

example {Q : Prop} {P1 P2 : HPred M} :
    SepLogic.Entails (P1 ∗ ⌜Q⌝ ∗ P2) (⌜Q⌝ ∗ P1 ∗ P2) := by xsimpl

example {A : Type} {f : A → HPred M} {P : HPred M} :
    SepLogic.Entails ((∃ₛ x, f x) ∗ P) (∃ₛ x, f x ∗ P) := by xsimpl

example {P1 P2 : HPred M} : SepLogic.Entails (P1 ∗ (P1 -∗ P2)) P2 := by xsimpl

example {P1 P2 : HPred M} : SepLogic.Entails P1 (P2 -∗ (P2 ∗ P1)) := by xsimpl

example {P1 : HPred M} : SepLogic.Entails (emp : HPred M) (P1 -∗ P1) := by xsimpl

example {P1 P2 P3 : HPred M} :
    SepLogic.Entails (P1 ∗ P2) (P1 ∗ (P3 -∗ (P3 ∗ P2))) := by xsimpl

end ClassNotation

end Indirection

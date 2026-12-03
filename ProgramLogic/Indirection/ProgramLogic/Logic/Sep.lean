module

public import Indirection.Base.Agree
public import Indirection.ProgramLogic.Logic.Notation
import Sep.SepLogic
import Sep.Xsimpl.Core
import Sep.GrwSepLogic
public import Sep.Reordering

public section

/-! # `HPred` as a separation logic

SepLaws and AffineSepLaws instances for HPred, and some Timeless instances. -/

namespace Indirection

open Generic

universe u v

notation:max "emp" => empSep

syntax:max (name := sepExists) "∃ₛ " Lean.explicitBinders ", " term : term

macro_rules
  | `(sepExists| ∃ₛ $xs:explicitBinders, $b:term) =>
      Lean.expandExplicitBinders ``HPred.ex xs b

@[app_unexpander HPred.ex] meta def unexpandEx : Lean.PrettyPrinter.Unexpander
  | `($(_) fun $x:ident => ∃ₛ $ys:binderIdent*, $body) =>
      `(∃ₛ $x:ident $ys*, $body)
  | `($(_) fun $x:ident => $body) => `(∃ₛ $x:ident, $body)
  | `($(_) fun ($x:ident : $_) => ∃ₛ $ys:binderIdent*, $body) =>
      `(∃ₛ $x:ident $ys*, $body)
  | `($(_) fun ($x:ident : $_) => $body) => `(∃ₛ $x:ident, $body)
  | _ => throw ()

section
variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

instance (priority := low) instAffineSepLawsHPred :
    AffineSepLaws.{0, v} (HPred M) Entails sepConj empSep prop HPred.ex wand where
  star_comm := fun _ _ => sepConj_comm
  star_assoc := fun _ _ _ => sepConj_assoc
  star_emp_l := fun _ => sepConj_emp_l
  star_emp_r := fun _ => sepConj_emp_r
  star_ex := fun _ _ => sepConj_ex_r
  entails_refl := fun _ => entails_refl
  entails_trans := Entails.trans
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
  entails_emp := fun _ _ _ => trivial

instance instAffineSepLawsHPredType :
    AffineSepLaws.{0, 1} (HPred M) Entails sepConj empSep prop HPred.ex wand :=
  instAffineSepLawsHPred

instance : Std.Associative (α := HPred M) sepConj := ⟨fun _ _ _ => sepConj_assoc⟩

instance : Std.Commutative (α := HPred M) sepConj := ⟨fun _ _ => sepConj_comm⟩

end

/-! # General tactic support -/

/-! ## Rewriting -/

section
variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

@[gcongr]
theorem entails_imp_entails {P1 P1' P2 P2' : HPred M} (h1 : P1' ⊢ P1) (h2 : P2 ⊢ P2') :
    (P1 ⊢ P2) → (P1' ⊢ P2') :=
  fun h => Entails.trans h1 (Entails.trans h h2)

attribute [gcongr] sepConj_mono bupd_mono persistently_mono
attribute [gcongr] HPred.later_mono HPred.except0_mono HPred.or_mono
  HPred.and_mono
attribute [gcongr] HPred.ex_mono HPred.all_mono
attribute [gcongr] wand_mono
attribute [gcongr] HPred.impl_mono

end

/-! ## ac_rfl support -/

macro "sep_ac" : tactic =>
  `(tactic| ac_rfl)

end Indirection

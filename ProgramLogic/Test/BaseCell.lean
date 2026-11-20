import Indirection.ProgramLogic.HeapLang.Rules
import Indirection.ProgramLogic.RA.Frac
import Indirection.ProgramLogic.RA.Prod

open scoped Classical
open scoped SepLogic

namespace Indirection

abbrev Config : Type := Option Frac × Option Frac

section

section TestSigLitmus
variable {V G : Type} [RA G] {P : Type}

abbrev TestSig (V G : Type) [RA G] : Type → Type :=
  RASumF InvF (RASumF (HeapF V) (RASumF (ConstRA G) RegF))

example : RAFunctor (TestSig V G) := inferInstance
example {P : Type} : URA (GHeap (TestSig V G) P) := inferInstance
example : RAFunctor (GHeap (TestSig V G)) := inferInstance

example : InG (TestSig V G) InvF := inferInstance
example : InG (TestSig V G) (HeapF V) := inferInstance
example : InG (TestSig V G) (ConstRA G) := inferInstance
example : InG (TestSig V G) RegF := inferInstance

example (a : Ag P) :
    InG.inj (M := TestSig V G) (F := InvF) a = .inl a := rfl
example (a : AuthMap Loc (Ex V)) :
    InG.inj (M := TestSig V G) (F := HeapF V) (P := P) a
      = .inr (.inl a) := rfl
example (a : G) :
    InG.inj (M := TestSig V G) (F := ConstRA G) (P := P) a
      = .inr (.inr (.inl a)) := rfl
example (a : AuthSet Loc) :
    InG.inj (M := TestSig V G) (F := RegF) (P := P) a
      = .inr (.inr (.inr a)) := rfl

end TestSigLitmus

section BaseCellLitmus
variable {P : Type}

example : URA (GHeap (BaseCell Val) P) := inferInstance
example : RAFunctor (GHeap (BaseCell Val)) := inferInstance

example : InG (BaseCell Val) InvF := inferInstance
example : InG (BaseCell Val) (HeapF Val) := inferInstance
example : InG (BaseCell Val) RegF := inferInstance
example : InG (BaseCell Val) MaskF := inferInstance

example (a : Ag P) :
    InG.inj (M := BaseCell Val) (F := InvF) a = .inl a := rfl
example (a : AuthMap Loc (Ex Val)) :
    InG.inj (M := BaseCell Val) (F := HeapF Val) (P := P) a
      = .inr (.inl a) := rfl
example (a : AuthSet Loc) :
    InG.inj (M := BaseCell Val) (F := RegF) (P := P) a
      = .inr (.inr (.inl a)) := rfl
example (a : DisjMask) :
    InG.inj (M := BaseCell Val) (F := MaskF) (P := P) a
      = .inr (.inr (.inr a)) := rfl

example (σ : RAMap Loc (Ex Val)) : HPred (BaseCell Val) := stInterp σ
example : HPred (BaseCell Val) := wsat
example (l : Loc) (v : Val) : HPred (BaseCell Val) := ptsto l v
example (ι : Loc) (Q : HPred (BaseCell Val)) : HPred (BaseCell Val) := ownInv ι Q

example : InG (RASumF (ConstRA Config) (BaseCell Val))
    (HeapF Val) := inferInstance
example (σ : RAMap Loc (Ex Val)) :
    HPred (RASumF (ConstRA Config) (BaseCell Val)) := stInterp σ

example : InG (RASumF (ConstRA Config) (BaseCell Val)) (ConstRA Config) :=
  inferInstance
example (γ : Loc) (x : Config) :
    Timeless (own (M := RASumF (ConstRA Config) (BaseCell Val)) γ x) := inferInstance

end BaseCellLitmus

end

end Indirection

module

import Indirection.ProgramLogic.Logic.Own
public import Indirection.ProgramLogic.GhostState
import Indirection.ProgramLogic.Logic.Sep

public section

open scoped Classical
open scoped SepLogic

namespace Indirection

/-! # Ghost state library for AuthMap

Ownership of an AuthMap, with AuthMap laws as proof rules.
-/

section GhostMapGen
variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M] {A : Type} [RA A] [InG M (MapF A)]

@[expose] def mapAuth (γ : Loc) (σ : RAMap Loc A) : HPred M := own γ (Auth.auth σ)

@[expose] def mapFrag (γ : Loc) (l : Loc) (a : A) : HPred M :=
  own γ (Auth.frag (RAMap.single l a))

instance timeless_mapAuth {γ : Loc} {σ : RAMap Loc A} :
    Timeless (mapAuth (M := M) γ σ) :=
  timeless_own

instance timeless_mapFrag {γ l : Loc} {a : A} :
    Timeless (mapFrag (M := M) γ l a) :=
  timeless_own

theorem mapAuth_valid {γ : Loc} {σ : RAMap Loc A} :
    mapAuth (M := M) γ σ ⊢ ⌜RA.valid σ⌝ := by
  intro k h
  exact (own_valid k h).1

theorem mapAuth_frag_valid {γ l : Loc} {σ : RAMap Loc A} {a : A} :
    (mapAuth (M := M) γ σ ∗ mapFrag γ l a) ⊢
      ⌜RA.valid (Auth.auth σ ⬝ Auth.frag (RAMap.single l a))⌝ :=
  entails_trans (entails_of_eq own_op.symm) own_valid

theorem mapFrag_op_valid {γ l : Loc} {a1 a2 : A} :
    (mapFrag (M := M) γ l a1 ∗ mapFrag γ l a2) ⊢ ⌜RA.valid (a1 ⬝ a2)⌝ := by
  intro k h
  show RA.valid (a1 ⬝ a2)
  have hown : (mapFrag (M := M) γ l a1 ∗ mapFrag γ l a2) ⊢
      own γ (Auth.frag (RAMap.single l a1) ⬝ Auth.frag (RAMap.single l a2)) :=
    entails_of_eq own_op.symm
  have hv := own_valid k (hown k h)
  rw [Auth.valid_eq] at hv
  have hvl := hv l
  rw [show (Auth.frag (RAMap.single l a1) ⬝
        Auth.frag (RAMap.single l a2) : AuthMap Loc A).2
      = RAMap.single l a1 ⬝ RAMap.single l a2 from rfl,
    RAMap.op_apply, RAMap.single_same, RAMap.single_same, OptionRA.op_some_some] at hvl
  exact hvl

theorem pcore_frag_single {l : Loc} {a : A} (ha : RA.pcore a = some a) :
    RA.pcore (Auth.frag (RAMap.single l a) : AuthMap Loc A) =
      some (Auth.frag (RAMap.single l a)) := by
  have hcore : RAMap.core (RAMap.single l a) = RAMap.single l a := by
    apply Finmap.ext_lookup; intro l'
    rw [RAMap.core_apply]
    by_cases hl : l' = l
    · subst hl; rw [RAMap.single_same]; exact ha
    · rw [RAMap.single_ne _ hl]; rfl
  show some ((none : Option (Ex (RAMap Loc A))), RAMap.core (RAMap.single l a)) = _
  rw [hcore]; rfl

theorem persistent_mapFrag {γ l : Loc} {a : A} (ha : RA.pcore a = some a) :
    Persistent (mapFrag (M := M) γ l a) :=
  persistent_own (pcore_frag_single ha)

theorem mapAuth_alloc_at {γ l : Loc} {σ : RAMap Loc A} {a : A}
    (hl : σ.lookup l = none)
    (hva : RA.valid a) :
    mapAuth (M := M) γ σ ⊢ |==> (mapAuth γ (σ.insert l a) ∗ mapFrag γ l a) := by
  unfold mapAuth mapFrag
  exact (own_bupd_eq (AuthMap.alloc_at_gen σ l a hl hva)).trans
    (bupd_mono (entails_of_eq own_op))

end GhostMapGen

section GhostMapEx
variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M] {β : Type} [InG M (MapF (Ex β))]

theorem mapAuth_agree {γ l : Loc} {σ : RAMap Loc (Ex β)} {v : β} :
    (mapAuth (M := M) γ σ ∗ mapFrag γ l (Ex.ex v)) ⊢ ⌜σ.lookup l = some (Ex.ex v)⌝ := by
  intro k h
  exact AuthMap.agree σ l v (mapAuth_frag_valid k h)

theorem mapAuth_upd {γ l : Loc} {σ : RAMap Loc (Ex β)} {v w : β} :
    ((mapAuth (M := M) γ σ ∗ mapFrag γ l (Ex.ex v)) : HPred M) ⊢
      |==> (mapAuth γ (σ.insert l (Ex.ex w)) ∗ mapFrag γ l (Ex.ex w)) := by
  unfold mapAuth mapFrag
  exact (entails_of_eq own_op.symm).trans
    ((own_bupd_eq (AuthMap.update σ l v w)).trans (bupd_mono (entails_of_eq own_op)))

end GhostMapEx

section GhostMapAg
variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M] {α : Type} [InG M (MapF (Ag α))]

theorem mapAuth_agree_ag {γ l : Loc} {σ : RAMap Loc (Ag α)} {v : α} :
    (mapAuth (M := M) γ σ ∗ mapFrag γ l (Ag.mk v)) ⊢ ⌜σ.lookup l = some (Ag.mk v)⌝ := by
  intro k h
  exact AuthMap.agree_ag σ l v (mapAuth_frag_valid k h)

theorem mapFrag_ag_agree {γ l : Loc} {v1 v2 : α} :
    (mapFrag (M := M) γ l (Ag.mk v1) ∗ mapFrag γ l (Ag.mk v2)) ⊢ ⌜v1 = v2⌝ := by
  intro k h
  exact Ag.agree (mapFrag_op_valid k h)

theorem persistent_mapFrag_ag {γ l : Loc} {v : α} :
    Persistent (mapFrag (M := M) γ l (Ag.mk v)) :=
  persistent_mapFrag (by
    show RA.pcore (Ag.mk v) = some (Ag.mk v)
    rfl)

theorem mapFrag_ag_dup {γ l : Loc} {v : α} :
    mapFrag (M := M) γ l (Ag.mk v) ⊢ (mapFrag γ l (Ag.mk v) ∗ mapFrag γ l (Ag.mk v)) :=
  persistent_mapFrag_ag.dup

end GhostMapAg

end Indirection

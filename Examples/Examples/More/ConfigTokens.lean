import Indirection.ProgramLogic.HeapLang.Rules
import Indirection.ProgramLogic.RA.Frac
import Indirection.ProgramLogic.RA.Prod
import Examples.More.SFtok

open scoped SepLogic

namespace Indirection
open Generic

abbrev Config : Type := Option Frac × Option SFtok

section

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M] [InG M (ConstRA Config)]

def ownG (γ : Loc) (x : Config) : HPred M := own γ x
def ownFrac (γ : Loc) (q : Frac) : HPred M := ownG γ (some q, none)
def ownSF (γ : Loc) (t : SFtok) : HPred M := ownG γ (none, some t)

instance timeless_ownG {γ : Loc} {x : Config} : Timeless (ownG (M := M) γ x) :=
  timeless_own

instance timeless_ownFrac {γ : Loc} {q : Frac} : Timeless (ownFrac (M := M) γ q) :=
  timeless_own

instance timeless_ownSF {γ : Loc} {t : SFtok} : Timeless (ownSF (M := M) γ t) :=
  timeless_own

theorem ownG_combine {γ : Loc} {x y : Config} :
    ((ownG γ x : HPred M) ∗ ownG γ y) ⊢ ownG γ (x ⬝ y) :=
  entails_of_eq own_op.symm

theorem ownG_split {γ : Loc} {x y : Config} :
    (ownG γ (x ⬝ y) : HPred M) ⊢ (ownG γ x ∗ ownG γ y) :=
  entails_of_eq own_op

theorem ownG_valid_at {γ : Loc} {x : Config} {k : Knot M}
    (h : ownG γ x k) : RA.valid x :=
  own_valid k h

theorem ownG_op_valid {γ : Loc} {x y : Config} :
    ((ownG γ x : HPred M) ∗ ownG γ y) ⊢
      |==> (⌜RA.valid (x ⬝ y)⌝ ∗ ownG γ (x ⬝ y)) :=
  own_op_valid.trans bupd_intro

theorem ownSF_ownFrac_alloc :
    (emp : HPred M) ⊢
      |==> (∃ₛ γ1, ∃ₛ γ2, ((ownSF γ1 .s : HPred M) ∗ ownFrac γ2 Frac.one)) := by
  have hvs : RA.valid ((none, some SFtok.s) : Config) := ⟨trivial, trivial⟩
  have hv1 : RA.valid ((some Frac.one, none) : Config) := by
    refine ⟨?_, trivial⟩; change (1 : ℚ) ≤ 1; norm_num
  grw [sepStar_emp_r_mpr (P := (emp : HPred M))]
  grw [sepStar_mono (own_alloc hvs) (own_alloc hv1)]
  grw [sepStar_bupd_frame_r]
  grw [bupd_mono sepStar_bupd_frame_l]
  grw [bupd_trans]
  apply bupd_mono
  grw [sepStar_ex_r]
  apply HPred.ex_elim; intro γ1
  grw [sepStar_ex_l]
  apply HPred.ex_elim; intro γ2
  refine entails_trans ?_ (sepEx_intro γ1)
  refine entails_trans ?_ (sepEx_intro γ2)
  rfl

theorem ownFrac_split {γ : Loc} {p q : Frac} :
    (ownFrac γ (p ⬝ q) : HPred M) ⊣⊢ (ownFrac γ p ∗ ownFrac γ q) := by
  have hpair : ((some p, none) ⬝ (some q, none) : Config) = (some (p ⬝ q), none) := rfl
  constructor
  · show ownG γ (some (p ⬝ q), none) ⊢ _
    rw [← hpair]; exact ownG_split
  · show _ ⊢ ownG γ (some (p ⬝ q), none)
    rw [← hpair]; exact ownG_combine

theorem ownFrac_half {γ : Loc} :
    (ownFrac γ Frac.one : HPred M) ⊣⊢ (ownFrac γ half ∗ ownFrac γ half) := by
  rw [← Frac.half_add_half]
  exact ownFrac_split

theorem ownFrac_valid {γ : Loc} {q : Frac} {k : Knot M}
    (h : ownFrac γ q k) : RA.valid q :=
  (ownG_valid_at h).1

theorem ownFrac_one_excl {γ : Loc} {q : Frac} {k : Knot M}
    (h : (ownFrac γ Frac.one ∗ ownFrac γ q) k) : False := by
  have hc := ownG_combine k h
  exact Frac.one_op_not_valid q (ownG_valid_at hc).1

theorem ownFrac_one_bot {γ : Loc} {q : Frac} :
    (ownFrac γ Frac.one ∗ ownFrac γ q : HPred M) ⊢
      |==> Falseₕ :=
  own_op_invalid (fun hval => Frac.one_op_not_valid q hval.1)

theorem ownFrac_one_half_bot {γ : Loc} :
    (ownFrac γ Frac.one ∗ ownFrac γ half : HPred M) ⊢
      |==> Falseₕ :=
  ownFrac_one_bot

theorem ownSF_s_f_bot {γ : Loc} :
    (ownSF γ .s ∗ ownSF γ .f : HPred M) ⊢ |==> Falseₕ :=
  own_op_invalid (fun hval => SFtok.s_f_not_valid hval.2)

section Persist

theorem persistent_ownSF_f {γ : Loc} : Persistent (ownSF γ SFtok.f : HPred M) := by
  show Persistent (own γ ((none, some SFtok.f) : Config))
  exact persistent_own rfl

theorem ownSF_f_dup {γ : Loc} : (ownSF γ .f : HPred M) ⊣⊢ (ownSF γ .f ∗ ownSF γ .f) := by
  constructor
  · exact persistent_ownSF_f.dup
  · have hff : ((none, some SFtok.f) ⬝ (none, some SFtok.f) : Config) = (none, some SFtok.f) :=
      Prod.ext rfl (congrArg some SFtok.f_dup)
    show _ ⊢ ownG γ (none, some SFtok.f)
    conv_rhs => rw [← hff]
    exact ownG_combine

end Persist

theorem ownSF_s_f_false {γ : Loc} {k : Knot M}
    (h : (ownSF γ .s ∗ ownSF γ .f) k) : False := by
  have hc := ownG_combine k h
  exact SFtok.s_f_not_valid (ownG_valid_at hc).2

theorem ownSF_s_s_false {γ : Loc} {k : Knot M}
    (h : (ownSF γ .s ∗ ownSF γ .s) k) : False := by
  have hc := ownG_combine k h
  exact SFtok.s_s_not_valid (ownG_valid_at hc).2

theorem ownSF_update {γ : Loc} : (ownSF γ .s : HPred M) ⊢ |==> (ownSF γ .f) := by
  have hcfg : ((none, some SFtok.s) : Config) ~~> (fun x => x = (none, some SFtok.f)) := by
    intro c hcv
    refine ⟨(none, some SFtok.f), rfl, ?_⟩
    cases c with
    | none =>
      refine ⟨trivial, ?_⟩
      show RA.valid (some SFtok.f); exact SFtok.f_valid
    | some cf =>
      obtain ⟨hv1, hv2⟩ := hcv
      refine ⟨hv1, ?_⟩
      show RA.valid ((some SFtok.f : Option SFtok) ⬝ cf.2)
      rw [RAMap.cell_valid_iff]
      have hs : RA.valid (RA.opM SFtok.s cf.2) := by
        have hv2' : RA.valid ((some SFtok.s : Option SFtok) ⬝ cf.2) := hv2
        rwa [RAMap.cell_valid_iff] at hv2'
      obtain ⟨b, hb, hvb⟩ := SFtok.s_update _ hs
      subst hb; exact hvb
  unfold ownSF ownG
  grw [own_bupd hcfg]
  apply bupd_mono
  refine HPred.ex_elim (fun g' => sepConj_pure_elim_l (fun hg' => ?_))
  subst hg'
  exact entails_refl

end

end Indirection

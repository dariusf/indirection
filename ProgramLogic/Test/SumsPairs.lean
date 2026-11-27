import Indirection.ProgramLogic.HeapLang.Tactics

/-! # Pairs and sums -/

set_option pp.fieldNotation false

open scoped Classical
open scoped Indirection.LangNotation SepNotation

namespace Indirection
open Generic

variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

example : (emp : HPred _) ⊢ {{(emp : HPred M)}} [e| fst (1, 2)] {{w. ⌜w = 1⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  xsimpl

example : (emp : HPred _) ⊢ {{(emp : HPred M)}} [e| snd (1, 2)] {{w. ⌜w = 2⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  xsimpl

example {v1 v2 : Val} : (emp : HPred _) ⊢
    {{(emp : HPred M)}} [e| fst ~[v| (~v1, ~v2)]] {{w. ⌜w = v1⌝}} := by
  exact hoare_fst

example {v1 v2 : Val} : (emp : HPred _) ⊢
    {{(emp : HPred M)}} [e| snd ~[v| (~v1, ~v2)]] {{w. ⌜w = v2⌝}} := by
  exact hoare_snd

example {v : Val} :
    (emp : HPred _) ⊢
        {{(emp : HPred M)}} [e| match ~[v| inl ~v] with inl x -> x | inr x -> 0] {{w. ⌜w = v⌝}} := by
  apply hoare_case_inl
  norm_subst
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  xsimpl

example {v : Val} :
    (emp : HPred _) ⊢
        {{(emp : HPred M)}} [e| match ~[v| inr ~v] with inl x -> 0 | inr x -> x] {{w. ⌜w = v⌝}} := by
  apply hoare_case_inr
  norm_subst
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  xsimpl

example : (emp : HPred _) ⊢
    {{(emp : HPred M)}} [e| match inr 3 with inl x -> 0 | inr x -> x + 1] {{w. ⌜w = 4⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  norm_num
  exact HPred.prop_intro trivial

example :
    (emp : HPred _) ⊢
        {{(emp : HPred M)}} [e| match inl () with inl x -> 0 | inr x -> x + 1] {{w. ⌜w = 0⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  xsimpl

example : (emp : HPred _) ⊢ {{(emp : HPred M)}} [e| (1 + 1, 2)] {{w. ⌜w = [v| (2, 2)]⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  norm_num
  exact HPred.prop_intro trivial

example : (emp : HPred _) ⊢ {{(emp : HPred M)}} [e| fst (1 + 1, 2)] {{w. ⌜w = 2⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  norm_num
  exact HPred.prop_intro trivial

example : (emp : HPred _) ⊢ {{(emp : HPred M)}} [e| (let x = 3 in x + 1) + 10] {{w. ⌜w = 14⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  norm_num
  exact HPred.prop_intro trivial

end Indirection

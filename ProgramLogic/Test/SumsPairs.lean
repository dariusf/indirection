import Indirection.ProgramLogic.HeapLang.Tactics

/-! # Pairs and sums -/

set_option pp.fieldNotation false

open scoped Classical
open scoped SepLogic
open scoped Indirection.LangNotation SepNotation

namespace Indirection
open Generic

variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

example : (emp : HPred _) ⊢ {{(emp : HPred M)}} (fstₑ ⟨1, 2⟩ₑ) {{w. ⌜w = 1⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  xsimpl

example : (emp : HPred _) ⊢ {{(emp : HPred M)}} (sndₑ ⟨1, 2⟩ₑ) {{w. ⌜w = 2⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  xsimpl

example {v1 v2 : Val} : (emp : HPred _) ⊢
    {{(emp : HPred M)}} (fstₑ ↑(⟨v1, v2⟩ᵥ)) {{w. ⌜w = v1⌝}} := by
  exact hoare_fst

example {v1 v2 : Val} : (emp : HPred _) ⊢
    {{(emp : HPred M)}} (sndₑ ↑(⟨v1, v2⟩ᵥ)) {{w. ⌜w = v2⌝}} := by
  exact hoare_snd

example {v : Val} :
    (emp : HPred _) ⊢
        {{(emp : HPred M)}} (caseₑ ↑(inlᵥ v) of inl "x" ⇒ #"x" | inr "x" ⇒ 0) {{w. ⌜w = v⌝}} := by
  apply hoare_case_inl
  norm_subst
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  xsimpl

example {v : Val} :
    (emp : HPred _) ⊢
        {{(emp : HPred M)}} (caseₑ ↑(inrᵥ v) of inl "x" ⇒ 0 | inr "x" ⇒ #"x") {{w. ⌜w = v⌝}} := by
  apply hoare_case_inr
  norm_subst
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  xsimpl

example : (emp : HPred _) ⊢
    {{(emp : HPred M)}} (caseₑ inrₑ 3 of inl "x" ⇒ 0 | inr "x" ⇒ #"x" +ₑ 1) {{w. ⌜w = 4⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  norm_num
  exact HPred.prop_intro trivial

example :
    (emp : HPred _) ⊢
        {{(emp : HPred M)}} (caseₑ inlₑ ↑unitᵥ of inl "x" ⇒ 0 | inr "x" ⇒ #"x" +ₑ 1) {{w. ⌜w = 0⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  xsimpl

example : (emp : HPred _) ⊢ {{(emp : HPred M)}} (⟨1 +ₑ 1, 2⟩ₑ) {{w. ⌜w = ⟨2, 2⟩ᵥ⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  norm_num
  exact HPred.prop_intro trivial

example : (emp : HPred _) ⊢ {{(emp : HPred M)}} (fstₑ ⟨1 +ₑ 1, 2⟩ₑ) {{w. ⌜w = 2⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  norm_num
  exact HPred.prop_intro trivial

example : (emp : HPred _) ⊢ {{(emp : HPred M)}} ((letₑ "x" := 3 in #"x" +ₑ 1) +ₑ 10) {{w. ⌜w = 14⌝}} := by
  hoare_pures
  hoare_frame hoare_val
  intro w; apply sepConj_pure_elim_l; rintro rfl
  norm_num
  exact HPred.prop_intro trivial

end Indirection

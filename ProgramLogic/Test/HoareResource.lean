import Indirection.ProgramLogic.HeapLang.Tactics

open scoped SepLogic
open scoped Indirection.LangNotation SepNotation

/-! # Hoare triples as resources -/

namespace Indirection
open Generic

section HoareTest
variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

variable {P : HPred M} {e : Expr} {Q : Val → HPred M}

/-! ## Calling a specification held as a hypothesis -/

theorem hoare_call : (emp : HPred _) ⊢ {{ {{P}} e {{v. Q v}} ∗ P}} e {{v. Q v}} :=
  hoare_of_wp hoare_elim

example {R : HPred M} (hR : R ⊢ hoare P e Q) : (emp : HPred _) ⊢ {{R ∗ P}} e {{v. Q v}} := by
  grw [hR]; exact hoare_call

/-! ## Duplication and sharing -/

example {R : HPred M} :
    (hoare P e Q ∗ R) ⊢ (hoare P e Q ∗ (hoare P e Q ∗ R)) := by
  nth_grw 1 [persistent_hoare.dup]
  exact sepConj_assoc_mp

example :
    (hoare P e Q ∗ (P ∗ P)) ⊢ ((hoare P e Q ∗ P) ∗ (hoare P e Q ∗ P)) := by
  nth_grw 1 [persistent_hoare.dup]
  xsimpl

example : (emp : HPred _) ⊢ {{(hoare P e Q ∗ P) ∗ (hoare P e Q ∗ P)}} (e ;; e.ren Nat.succ)
    {{_v. Trueₕ}} := by
  apply hoare_bind (h1 := by grw [← hoare_frame (R := hoare P e Q ∗ P)]; exact hoare_call)
  intro v
  rw [show Expr.subst0 (Lang.Expr.U.ren Nat.succ e) (↑v) = e by
    simp only [Lang.Expr.U.subst0, Lang.Expr.U.subst_shift, Lang.Expr.U.subst_id]]
  grw [← hoare_post (fun _ => HPred.true_intro)]
  grw [← hoare_pre (entails_of_eq (SepLogic.star_comm _ _)), ← hoare_frame]
  exact hoare_call

/-! ## Löb: a recursive program -/

theorem hoare_rec_call {body : Expr} {a : Val} {Φ : Val → HPred M}
    (h : (emp : HPred _) ⊢ {{ {{P}} (.app (.val (.recc body)) (.val a)) {{v. Φ v}} ∗ P}}
      (recUnfold body a) {{v. Φ v}}) :
    (emp : HPred _) ⊢ {{P}} (.app (.val (.recc body)) (.val a)) {{v. Φ v}} :=
  hoare_rec_spec (wp_of_hoare h)

def loopProg : Expr := ↑(μₑ (#1 @ₑ #0)) @ₑ ↑unitᵥ

theorem loop_spec {Φ : Val → HPred M} : (emp : HPred _) ⊢ {{(emp : HPred M)}} loopProg {{v. Φ v}} :=
  hoare_rec_call hoare_call

/-! ## `hoare` is an opaque atom -/

example {R : HPred M} :
    ((hoare P e Q ∗ R) ∗ hoare P e Q) =
      (R ∗ (hoare P e Q ∗ hoare P e Q)) := by
  sep_ac

end HoareTest

end Indirection

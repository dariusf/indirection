import Sep.Reordering
import Indirection.ProgramLogic.HeapLang.Rules

/-! # Tests for `grw` over `⊢` and into a triple -/

namespace Indirection

open scoped SepLogic

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

section Entailment
variable (A B C D X : HPred M)

/-! ## Direction -/

example (law : A ⊢ B) (h : B ⊢ X) : A ⊢ X := by
  grw [law]; exact h

example (law : A ⊢ B) (h : X ⊢ A) : X ⊢ B := by
  grw [← law]; exact h

/-! ## Deep inside ∗ -/

example (law : A ⊢ B) (h : C ∗ (B ∗ D) ⊢ X) : C ∗ (A ∗ D) ⊢ X := by
  grw [law]; exact h

example (law : A ⊢ B) (h : X ⊢ (C ∗ A) ∗ D) : X ⊢ (C ∗ B) ∗ D := by
  grw [← law]; exact h

/-! ## Under modalities and other connectives -/

example (law : A ⊢ B) (h : (|==> B) ⊢ X) : (|==> A) ⊢ X := by
  grw [law]; exact h

example (law : A ⊢ B) (h : X ⊢ |==> A) : X ⊢ |==> B := by
  grw [← law]; exact h

example (law : A ⊢ B) (h : X ⊢ |==> (▷ (C ∗ A))) : X ⊢ |==> (▷ (C ∗ B)) := by
  grw [← law]; exact h

example (law : A ⊢ B) (h : (□ B) ⊢ X) : (□ A) ⊢ X := by
  grw [law]; exact h

example (law : A ⊢ B) (h : (B ∨ₕ C) ⊢ X) : (A ∨ₕ C) ⊢ X := by
  grw [law]; exact h

example (law : A ⊢ B) (h : (B ∧ₕ C) ⊢ X) : (A ∧ₕ C) ⊢ X := by
  grw [law]; exact h

example (law : A ⊢ B) (h : (A -∗ C) ⊢ X) : (B -∗ C) ⊢ X := by
  grw [← law]; exact h

example (law : A ⊢ B) (h : (C -∗ B) ⊢ X) : (C -∗ A) ⊢ X := by
  grw [law]; exact h

/-! ## `∃ₛ` -/

example (F G : Nat → HPred M) (law : ∀ n, F n ⊢ G n) :
    (∃ₛ n, F n) ∗ A ⊢ (∃ₛ n, G n) ∗ A := by
  gcongr
  exact law _

/-! ## Multiple, and `at h` -/

example (l1 : A ⊢ B) (l2 : B ⊢ C) (h : C ∗ X ⊢ X) : A ∗ X ⊢ X := by
  grw [l1, l2]; exact h

example (law : A ⊢ B) (h : X ⊢ A ∗ C) : X ⊢ B ∗ C := by
  grw [law] at h
  exact h

/-! ## With sl_pull -/

example (law : A ∗ A ⊢ B) (h : B ∗ (C ∗ D) ⊢ X) : A ∗ (C ∗ (A ∗ D)) ⊢ X := by
  sl_perm (A ∗ A) ∗ (C ∗ D)
  grw [law]
  exact h

example (law : C ∗ A ⊢ B) (h : D ∗ B ⊢ X) : C ∗ (D ∗ A) ⊢ X := by
  sl_pull D
  grw [law]
  exact h

end Entailment

/-! ## A triple's precondition -/

section Triple
variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

example (A B X : HPred M) (e : Expr) (Q : Val → HPred M) (law : A ⊢ B)
    (h : (emp : HPred _) ⊢ {{B ∗ X}} e {{v. Q v}}) : (emp : HPred _) ⊢ {{A ∗ X}} e {{v. Q v}} := by
  grw [law]
  exact h

example (ι : Loc) (P X : HPred M) (e : Expr) (Q : Val → HPred M)
    (h : (emp : HPred _) ⊢ {{X ∗ (ownInv ι P ∗ ownInv ι P)}} e {{v. Q v}}) :
    (emp : HPred _) ⊢ {{X ∗ ownInv ι P}} e {{v. Q v}} := by
  grw [ownInv_dup]
  exact h

example (A B : HPred M) (e : Expr) (Q : Val → HPred M) (law : A ⊢ B)
    (h : (emp : HPred _) ⊢ {{B ∗ B}} e {{v. Q v}}) : (emp : HPred _) ⊢ {{A ∗ B}} e {{v. Q v}} := by
  fail_if_success grw [← law]
  grw [law]
  exact h

example (A B C X : HPred M) (e : Expr) (Q : Val → HPred M) (l1 : A ⊢ B) (l2 : B ∗ C ⊢ X)
    (h : (emp : HPred _) ⊢ {{X}} e {{v. Q v}}) : (emp : HPred _) ⊢ {{C ∗ A}} e {{v. Q v}} := by
  sl_perm A ∗ C
  grw [l1, l2]
  exact h

end Triple

end Indirection

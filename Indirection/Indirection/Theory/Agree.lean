module

public import Indirection.Base.Agree

@[expose] public section

open scoped Indirection.Concrete

namespace Indirection

open Generic

section
variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

theorem agree_refl {P : HPred M} : (empSep : HPred M) ⊢ (P ≡ₕ P) := fun _ _ _ _ => Iff.rfl

theorem agree_trans {P1 P2 P3 : HPred M} :
    ((P1 ≡ₕ P2) ∧ₕ (P2 ≡ₕ P3)) ⊢ (P1 ≡ₕ P3) :=
  fun _ h k1 hk => (h.1 k1 hk).trans (h.2 k1 hk)

theorem agree_and {P1 P2 Q1 Q2 : HPred M} :
    ((P1 ≡ₕ Q1) ∧ₕ (P2 ≡ₕ Q2)) ⊢ ((P1 ∧ₕ P2) ≡ₕ (Q1 ∧ₕ Q2)) :=
  fun _ h => agreeAt_and h.1 h.2

theorem agree_impl {P1 P2 Q1 Q2 : HPred M} :
    ((P1 ≡ₕ Q1) ∧ₕ (P2 ≡ₕ Q2)) ⊢ ((P1 →ₕ P2) ≡ₕ (Q1 →ₕ Q2)) :=
  fun _ h => agreeAt_impl h.1 h.2

theorem agree_sep {P1 P2 Q1 Q2 : HPred M} :
    ((P1 ≡ₕ Q1) ∧ₕ (P2 ≡ₕ Q2)) ⊢ ((P1 ∗ P2) ≡ₕ (Q1 ∗ Q2)) :=
  fun _ h => agreeAt_sep h.1 h.2

theorem agree_wand {P1 P2 Q1 Q2 : HPred M} :
    ((P1 ≡ₕ Q1) ∧ₕ (P2 ≡ₕ Q2)) ⊢ ((P1 -∗ P2) ≡ₕ (Q1 -∗ Q2)) :=
  fun _ h => agreeAt_wand h.1 h.2

theorem agree_pers {P Q : HPred M} : (P ≡ₕ Q) ⊢ ((□ P) ≡ₕ (□ Q)) :=
  fun _ h => agreeAt_pers h

theorem agree_later {P Q : HPred M} : (P ≡ₕ Q) ⊢ ((▷ P) ≡ₕ (▷ Q)) :=
  fun _ h => agreeAt_later fun k1 hk => h k1 (Nat.le_of_lt hk)

theorem agree_all {α : Type} {V W : α → HPred M} :
    (∀ₕ a. (V a ≡ₕ W a)) ⊢ ((∀ₕ a. V a) ≡ₕ (∀ₕ a. W a)) :=
  fun _ h => agreeAt_all fun a => h a

theorem agree_ex {α : Type} {V W : α → HPred M} :
    (∀ₕ a. (V a ≡ₕ W a)) ⊢ ((HPred.ex V) ≡ₕ (HPred.ex W)) :=
  fun _ h => agreeAt_ex fun a => h a

theorem agree_persistent {P Q : HPred M} : (P ≡ₕ Q) = □ (P ≡ₕ Q) := rfl

theorem agree_dup {P Q : HPred M} : (P ≡ₕ Q) ⊢ ((P ≡ₕ Q) ∗ (P ≡ₕ Q)) :=
  agree_persistent (M := M) (P := P) (Q := Q) ▸ persistently_dup (P := (P ≡ₕ Q))

theorem agree_rewrite {P Q : HPred M} (F : HPred M → HPred M)
    (hF : (P ≡ₕ Q) ⊢ (F P ≡ₕ F Q)) :
    ((P ≡ₕ Q) ∗ F P) ⊢ F Q :=
  (sepConj_mono_l hF).trans agree_elim

theorem eq_of_agree {P Q : HPred M} (h : ∀ k : Knot M, (P ≡ₕ Q) k) : P = Q :=
  HPred.ext fun k => h k k (Nat.le_refl _)

end

end Indirection

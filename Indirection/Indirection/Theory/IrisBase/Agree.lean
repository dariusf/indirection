module

public import Indirection.Theory.IrisBase.Separation

@[expose] public section

namespace Indirection.Iris

variable {M : Type} [UCMRA M]

def AgreeAt (n : Nat) (P Q : UPred M) : Prop := P ≡{n}≡ Q

theorem agreeAt_refl {n : Nat} {P : UPred M} : AgreeAt n P P := fun _ _ _ _ => Iff.rfl

theorem agreeAt_and {n : Nat} {P1 P2 Q1 Q2 : UPred M}
    (h1 : AgreeAt n P1 Q1)
    (h2 : AgreeAt n P2 Q2) :
    AgreeAt n (P1 ∧ₕ P2) (Q1 ∧ₕ Q2) :=
  fun k x hk hv => and_congr (h1 k x hk hv) (h2 k x hk hv)

theorem agreeAt_or {n : Nat} {P1 P2 Q1 Q2 : UPred M}
    (h1 : AgreeAt n P1 Q1)
    (h2 : AgreeAt n P2 Q2) :
    AgreeAt n (P1 ∨ₕ P2) (Q1 ∨ₕ Q2) :=
  fun k x hk hv => or_congr (h1 k x hk hv) (h2 k x hk hv)

theorem agreeAt_all {α : Type} {n : Nat} {f g : α → UPred M}
    (h : ∀ a, AgreeAt n (f a) (g a)) :
    AgreeAt n (∀ₛ a, f a) (∀ₛ a, g a) :=
  fun k x hk hv => forall_congr' (fun a => h a k x hk hv)

theorem agreeAt_ex {α : Type} {n : Nat} {f g : α → UPred M}
    (h : ∀ a, AgreeAt n (f a) (g a)) :
    AgreeAt n (UPred.ex f) (UPred.ex g) :=
  fun k x hk hv => exists_congr (fun a => h a k x hk hv)

theorem agreeAt_impl {n : Nat} {P1 P2 Q1 Q2 : UPred M}
    (h1 : AgreeAt n P1 Q1)
    (h2 : AgreeAt n P2 Q2) :
    AgreeAt n (P1 →ₕ P2) (Q1 →ₕ Q2) := by
  intro k x hk hv
  constructor
  · intro hi k1 y hle hk1 hq
    have hk2 : k1 ≤ n := Nat.le_trans hk1 hk
    exact (h2 k1 y.val hk2 y.property).mp (hi k1 y hle hk1 ((h1 k1 y.val hk2 y.property).mpr hq))
  · intro hi k1 y hle hk1 hq
    have hk2 : k1 ≤ n := Nat.le_trans hk1 hk
    exact (h2 k1 y.val hk2 y.property).mpr (hi k1 y hle hk1 ((h1 k1 y.val hk2 y.property).mp hq))

theorem agreeAt_sep {n : Nat} {P1 P2 Q1 Q2 : UPred M}
    (h1 : AgreeAt n P1 Q1)
    (h2 : AgreeAt n P2 Q2) :
    AgreeAt n (P1 ∗ P2) (Q1 ∗ Q2) := by
  intro k x hk hv
  constructor
  · rintro ⟨x1, x2, hx, ha, hb⟩
    exact ⟨x1, x2, hx, (h1 k x1 hk _).mp ha, (h2 k x2 hk _).mp hb⟩
  · rintro ⟨x1, x2, hx, ha, hb⟩
    exact ⟨x1, x2, hx, (h1 k x1 hk _).mpr ha, (h2 k x2 hk _).mpr hb⟩

theorem agreeAt_wand {n : Nat} {P1 P2 Q1 Q2 : UPred M}
    (h1 : AgreeAt n P1 Q1)
    (h2 : AgreeAt n P2 Q2) :
    AgreeAt n (P1 -∗ P2) (Q1 -∗ Q2) := by
  intro k x hk hv
  constructor
  · intro hw k1 y hk1 hvy hx
    have hk2 : k1 ≤ n := Nat.le_trans hk1 hk
    exact (h2 k1 _ hk2 hvy).mp (hw k1 y hk1 hvy ((h1 k1 y hk2 _).mpr hx))
  · intro hw k1 y hk1 hvy hx
    have hk2 : k1 ≤ n := Nat.le_trans hk1 hk
    exact (h2 k1 _ hk2 hvy).mpr (hw k1 y hk1 hvy ((h1 k1 y hk2 _).mp hx))

theorem agreeAt_bupd {n : Nat} {P Q : UPred M}
    (h : AgreeAt n P Q) :
    AgreeAt n (|==> P) (|==> Q) := by
  intro k x hk hv
  constructor
  · intro hb k1 yf hk1 hvf
    obtain ⟨y, hv2, hx⟩ := hb k1 yf hk1 hvf
    have hk2 : k1 ≤ n := Nat.le_trans hk1 hk
    exact ⟨y, hv2, (h k1 y hk2 _).mp hx⟩
  · intro hb k1 yf hk1 hvf
    obtain ⟨y, hv2, hx⟩ := hb k1 yf hk1 hvf
    have hk2 : k1 ≤ n := Nat.le_trans hk1 hk
    exact ⟨y, hv2, (h k1 y hk2 _).mpr hx⟩

theorem agreeAt_sepAll {α : Type} {n : Nat} {f g : α → UPred M}
    (h : ∀ a, AgreeAt n (f a) (g a)) (l : List α) :
    AgreeAt n (sepAll (l.map f)) (sepAll (l.map g)) := by
  induction l with
  | nil => exact agreeAt_refl
  | cons a t ih => exact agreeAt_sep (h a) ih

theorem agreeAt_pers {n : Nat} {P Q : UPred M} (h : AgreeAt n P Q) :
    AgreeAt n (□ P) (□ Q) :=
  fun k x hk hv => h k (UCMRA.core x) hk (UCMRA.core_validN hv)

def AgreeLt (n : Nat) (P Q : UPred M) : Prop := ∀ m, m < n → P ≡{m}≡ Q

theorem agreeAt_of_agreeLt {n m : Nat} {P Q : UPred M}
    (h : AgreeLt n P Q)
    (hm : m < n) :
    AgreeAt m P Q := by
  exact h m hm

theorem agreeAt_later {n : Nat} {P Q : UPred M}
    (h : AgreeLt n P Q) :
    AgreeAt n (▷ P) (▷ Q) := by
  intro k x hk hv
  constructor
  · exact fun hb k1 hl => (h k1 (Nat.lt_of_lt_of_le hl hk) k1 x (Nat.le_refl k1) _).mp (hb k1 hl)
  · exact fun hb k1 hl => (h k1 (Nat.lt_of_lt_of_le hl hk) k1 x (Nat.le_refl k1) _).mpr (hb k1 hl)

def agree (P Q : UPred M) : UPred M :=
  ⟨fun n _ => AgreeAt n P Q,
    fun h _ hn k1 x hk1 => h k1 x (Nat.le_trans hk1 hn)⟩

scoped infix:50 " ≡ₕ " => agree

theorem agree_symm {P Q : UPred M} : (P ≡ₕ Q) ⊢ (Q ≡ₕ P) := fun _ _ h k x hk hv => (h k x hk hv).symm

theorem agree_elim {P Q : UPred M} : ((P ≡ₕ Q) ∗ P) ⊢ Q := by
  rintro n x ⟨x1, x2, hx, h1, h2⟩
  apply Q.mono ((h1 n x2 (Nat.le_refl n) _).mp h2) _ (Nat.le_refl n)
  exact CMRA.includedN_trans (CMRA.includedN_op_right x1 x2) hx

theorem later_agree_elim {P Q : UPred M} :
    ((▷ (P ≡ₕ Q)) ∗ ▷ Q) ⊢ ▷ P :=
  later_sepConj_mpr.trans
    (UPred.later_mono ((sepConj_mono_l agree_symm).trans agree_elim))

end Indirection.Iris

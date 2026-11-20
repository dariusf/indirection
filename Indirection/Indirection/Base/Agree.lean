module

public import Indirection.Base.Rec
public import Indirection.Base.Separation

@[expose] public section

open scoped Classical
open scoped Indirection.Concrete

namespace Indirection

open Generic

section
variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

def AgreeAt (n : Nat) (P Q : HPred M) : Prop := ∀ k : Knot M, k.level ≤ n → (P k ↔ Q k)

theorem agreeAt_refl {n : Nat} {P : HPred M} : AgreeAt n P P := fun _ _ => Iff.rfl

theorem agreeAt_and {n : Nat} {P1 P2 Q1 Q2 : HPred M}
    (h1 : AgreeAt n P1 Q1)
    (h2 : AgreeAt n P2 Q2) :
    AgreeAt n (P1 ∧ₕ P2) (Q1 ∧ₕ Q2) :=
  fun k hk => and_congr (h1 k hk) (h2 k hk)

theorem agreeAt_or {n : Nat} {P1 P2 Q1 Q2 : HPred M}
    (h1 : AgreeAt n P1 Q1)
    (h2 : AgreeAt n P2 Q2) :
    AgreeAt n (P1 ∨ₕ P2) (Q1 ∨ₕ Q2) :=
  fun k hk => or_congr (h1 k hk) (h2 k hk)

theorem agreeAt_all {α : Type} {n : Nat} {f g : α → HPred M}
    (h : ∀ a, AgreeAt n (f a) (g a)) :
    AgreeAt n (∀ₕ a. f a) (∀ₕ a. g a) :=
  fun k hk => forall_congr' (fun a => h a k hk)

theorem agreeAt_ex {α : Type} {n : Nat} {f g : α → HPred M}
    (h : ∀ a, AgreeAt n (f a) (g a)) :
    AgreeAt n (HPred.ex f) (HPred.ex g) :=
  fun k hk => exists_congr (fun a => h a k hk)

theorem agreeAt_impl {n : Nat} {P1 P2 Q1 Q2 : HPred M}
    (h1 : AgreeAt n P1 Q1)
    (h2 : AgreeAt n P2 Q2) :
    AgreeAt n (P1 →ₕ P2) (Q1 →ₕ Q2) := by
  intro k hk
  constructor
  · intro hi k1 hfut hq
    have hk1 : k1.level ≤ n := Nat.le_trans (necR_ext_level hfut) hk
    exact (h2 k1 hk1).mp (hi k1 hfut ((h1 k1 hk1).mpr hq))
  · intro hi k1 hfut hq
    have hk1 : k1.level ≤ n := Nat.le_trans (necR_ext_level hfut) hk
    exact (h2 k1 hk1).mpr (hi k1 hfut ((h1 k1 hk1).mp hq))

theorem agreeAt_sep {n : Nat} {P1 P2 Q1 Q2 : HPred M}
    (h1 : AgreeAt n P1 Q1)
    (h2 : AgreeAt n P2 Q2) :
    AgreeAt n (P1 ∗ P2) (Q1 ∗ Q2) := by
  intro k hk
  constructor
  · rintro ⟨k1, k2, hj, ha, hb⟩
    exact ⟨k1, k2, hj, (h1 _ (Nat.le_trans (Nat.le_of_eq hj.level_left) hk)).mp ha,
      (h2 _ (Nat.le_trans (Nat.le_of_eq hj.level_right) hk)).mp hb⟩
  · rintro ⟨k1, k2, hj, ha, hb⟩
    exact ⟨k1, k2, hj, (h1 _ (Nat.le_trans (Nat.le_of_eq hj.level_left) hk)).mpr ha,
      (h2 _ (Nat.le_trans (Nat.le_of_eq hj.level_right) hk)).mpr hb⟩

theorem agreeAt_wand {n : Nat} {P1 P2 Q1 Q2 : HPred M}
    (h1 : AgreeAt n P1 Q1)
    (h2 : AgreeAt n P2 Q2) :
    AgreeAt n (P1 -∗ P2) (Q1 -∗ Q2) := by
  intro k hk
  constructor
  · intro hw k1 hnec kx kc hj hx
    have hkc : kc.level ≤ n :=
      Nat.le_trans (Nat.le_of_eq hj.level_left.symm) (Nat.le_trans (necR_level hnec) hk)
    have hkx : kx.level ≤ n := Nat.le_trans (Nat.le_of_eq hj.level_right) hkc
    exact (h2 _ hkc).mp (hw k1 hnec kx kc hj ((h1 _ hkx).mpr hx))
  · intro hw k1 hnec kx kc hj hx
    have hkc : kc.level ≤ n :=
      Nat.le_trans (Nat.le_of_eq hj.level_left.symm) (Nat.le_trans (necR_level hnec) hk)
    have hkx : kx.level ≤ n := Nat.le_trans (Nat.le_of_eq hj.level_right) hkc
    exact (h2 _ hkc).mpr (hw k1 hnec kx kc hj ((h1 _ hkx).mp hx))

theorem agreeAt_bupd {n : Nat} {P Q : HPred M}
    (h : AgreeAt n P Q) :
    AgreeAt n (|==> P) (|==> Q) := by
  intro k hk
  constructor
  · intro hb k1 hnec kf kt hj
    obtain ⟨k2, kt2, hj2, hx⟩ := hb k1 hnec kf kt hj
    have hk2 : k2.level ≤ n :=
      Nat.le_trans (Nat.le_of_eq (hj.level_frame hj2)) (Nat.le_trans (necR_level hnec) hk)
    exact ⟨k2, kt2, hj2, (h _ hk2).mp hx⟩
  · intro hb k1 hnec kf kt hj
    obtain ⟨k2, kt2, hj2, hx⟩ := hb k1 hnec kf kt hj
    have hk2 : k2.level ≤ n :=
      Nat.le_trans (Nat.le_of_eq (hj.level_frame hj2)) (Nat.le_trans (necR_level hnec) hk)
    exact ⟨k2, kt2, hj2, (h _ hk2).mpr hx⟩

theorem agreeAt_sepAll {α : Type} {n : Nat} {f g : α → HPred M}
    (h : ∀ a, AgreeAt n (f a) (g a)) (l : List α) :
    AgreeAt n (sepAll (l.map f)) (sepAll (l.map g)) := by
  induction l with
  | nil => exact agreeAt_refl
  | cons a t ih => exact agreeAt_sep (h a) ih

theorem agreeAt_pers {n : Nat} {P Q : HPred M} (h : AgreeAt n P Q) :
    AgreeAt n (□ P) (□ Q) :=
  fun k hk => h (coreW k) hk

def AgreeLt (n : Nat) (P Q : HPred M) : Prop := ∀ k : Knot M, k.level < n → (P k ↔ Q k)

theorem agreeAt_of_agreeLt {n m : Nat} {P Q : HPred M}
    (h : AgreeLt n P Q)
    (hm : m < n) :
    AgreeAt m P Q := by
  intro k hk
  exact h k (Nat.lt_of_le_of_lt hk hm)

theorem agreeAt_later {n : Nat} {P Q : HPred M}
    (h : AgreeLt n P Q) :
    AgreeAt n (▷ P) (▷ Q) := by
  intro k hk
  constructor
  · exact fun hb k1 hl => (h k1 (Nat.lt_of_lt_of_le (laterR_level hl) hk)).mp (hb k1 hl)
  · exact fun hb k1 hl => (h k1 (Nat.lt_of_lt_of_le (laterR_level hl) hk)).mpr (hb k1 hl)

def agree (P Q : HPred M) : HPred M :=
  ⟨fun k => ∀ k1 : Knot M, k1.level ≤ k.level → (P k1 ↔ Q k1),
    fun _ _ h hnec k1 hk1 => h k1 (Nat.le_trans hk1 (necR_ext_level hnec))⟩

infix:50 " ≡ₕ " => agree

theorem agree_symm {P Q : HPred M} : (P ≡ₕ Q) ⊢ (Q ≡ₕ P) := fun _ h k1 hk => (h k1 hk).symm

theorem agree_elim {P Q : HPred M} : ((P ≡ₕ Q) ∗ P) ⊢ Q := by
  rintro k ⟨_, _, ⟨x1, x2, heq, rfl, rfl⟩, h1, h2⟩
  refine hpred_kext Q (k' := k) ?_ ((h1 (Knot.mk' x2 (RA.valid_op_right_of_eq heq k.property))
    (Nat.le_refl _)).mp h2)
  exact kext_of_op (z := x1)
    (congrArg (fun y => (⟨k.level, y⟩ : RawKnot M)) (heq.trans (RA.op_comm x1 x2)))

theorem later_agree_elim {P Q : HPred M} :
    ((▷ (P ≡ₕ Q)) ∗ ▷ Q) ⊢ ▷ P :=
  later_sepConj_mpr.trans
    (HPred.later_mono ((sepConj_mono_l agree_symm).trans agree_elim))

end

end Indirection

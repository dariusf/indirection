module

public import Indirection.Theory.IrisBase.CMRA

@[expose] public section

namespace Indirection.Iris

structure ValidAt (M : Type) [UCMRA M] (n : Nat) where
  val : M
  property : ✓{n} val

instance {M : Type} [UCMRA M] {n : Nat} : CoeOut (ValidAt M n) M := ⟨ValidAt.val⟩

def ValidAt.le {M : Type} [UCMRA M] {n m : Nat} (h : m ≤ n) (x : ValidAt M n) : ValidAt M m :=
  ⟨x.val, CMRA.validN_mono h x.property⟩

structure UPred (M : Type) [UCMRA M] where
  holds : (n : Nat) → ValidAt M n → Prop
  mono : ∀ {n1 n2 : Nat} {x1 : ValidAt M n1} {x2 : ValidAt M n2},
    holds n1 x1 → x1.val ≼{n2} x2.val → n2 ≤ n1 → holds n2 x2

variable {M : Type} [UCMRA M]

instance : CoeFun (UPred M) (fun _ => (n : Nat) → ValidAt M n → Prop) := ⟨UPred.holds⟩

theorem UPred.ext {P Q : UPred M}
    (h : ∀ n x, P n x ↔ Q n x) :
    P = Q := by
  cases P
  cases Q
  congr
  exact funext fun n => funext fun x => propext (h n x)

theorem UPred.ne (P : UPred M) {n : Nat} {x y : ValidAt M n}
    (h1 : P n x)
    (h2 : x.val ≡{n}≡ y.val) :
    P n y :=
  P.mono h1 (UCMRA.includedN_of_dist h2) (Nat.le_refl n)

theorem UPred.mono_index (P : UPred M) {n m : Nat} {x : ValidAt M n}
    (h1 : m ≤ n)
    (h2 : P n x) :
    P m (x.le h1) :=
  P.mono h2 (UCMRA.includedN_refl x.val) h1

instance : OFE (UPred M) where
  dist n P Q := ∀ m (x : M), m ≤ n → (h : ✓{m} x) → (P m ⟨x, h⟩ ↔ Q m ⟨x, h⟩)
  dist_refl _ _ _ _ _ _ := Iff.rfl
  dist_symm h m x hm hx := (h m x hm hx).symm
  dist_trans h1 h2 m x hm hx := (h1 m x hm hx).trans (h2 m x hm hx)
  dist_mono h1 h2 m x hm hx := h2 m x (Nat.le_trans hm h1) hx
  eq_of_dist h := UPred.ext fun n x => h n n x.val (Nat.le_refl n) x.property

instance : COFE (UPred M) where
  compl c := {
    holds := fun n x => ∀ m (h : m ≤ n), c.car m m (x.le h)
    mono := fun h1 h2 h3 m hm => (c.car m).mono (h1 m (Nat.le_trans hm h3))
      (CMRA.includedN_mono hm h2) (Nat.le_refl m) }
  conv n c m x hm hx := by
    constructor
    · intro h
      exact (c.cauchy hm m x (Nat.le_refl m) hx).mpr (h m (Nat.le_refl m))
    · intro h k hk
      have hx2 := CMRA.validN_mono hk hx
      exact (c.cauchy (Nat.le_trans hk hm) k x (Nat.le_refl k) hx2).mp
        ((c.car n).mono_index hk h)

def Entails (P Q : UPred M) : Prop := ∀ n (x : ValidAt M n), P n x → Q n x

scoped infix:25 " ⊢ " => Entails

@[refl]
theorem entails_refl {P : UPred M} : P ⊢ P := fun _ _ h => h

theorem Entails.trans {P Q R : UPred M}
    (h1 : P ⊢ Q)
    (h2 : Q ⊢ R) :
    P ⊢ R :=
  fun n x h => h2 n x (h1 n x h)

instance : Trans (α := UPred M) Entails Entails Entails where
  trans := Entails.trans

theorem entails_of_eq {P Q : UPred M}
    (h : P = Q) :
    P ⊢ Q :=
  h ▸ entails_refl

theorem entails_antisym {P Q : UPred M}
    (h1 : P ⊢ Q)
    (h2 : Q ⊢ P) :
    P = Q :=
  UPred.ext fun n x => ⟨h1 n x, h2 n x⟩

end Indirection.Iris

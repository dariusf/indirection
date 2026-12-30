module

public import Indirection.Theory.IrisBase.Logic

@[expose] public section

namespace Indirection.Iris

universe u v

section
variable {M : Type} [UCMRA M]

instance {X : Type} {α : Type u} [OFE α] : OFE (X → α) where
  dist n f g := ∀ x, f x ≡{n}≡ g x
  dist_refl n f x := dist_refl n (f x)
  dist_symm h x := dist_symm (h x)
  dist_trans h1 h2 x := dist_trans (h1 x) (h2 x)
  dist_mono h1 h2 x := dist_mono h1 (h2 x)
  eq_of_dist h := funext fun x => eq_of_dist fun n => h n x

instance {X : Type} {α : Type u} [COFE α] : COFE (X → α) where
  compl c x := compl ⟨fun n => c.car n x, fun h => c.cauchy h x⟩
  conv n _ _ := conv n _

instance : Inhabited (UPred M) := ⟨Falseₕ⟩

def Contractive {α : Type u} {β : Type v} [OFE α] [OFE β] (f : α → β) : Prop :=
  ∀ (n : Nat) (P Q : α),
    (∀ m, m < n → P ≡{m}≡ Q) →
    f P ≡{n}≡ f Q

def Nonexpansive {α : Type u} {β : Type v} [OFE α] [OFE β] (f : α → β) : Prop :=
  ∀ (n : Nat) (P Q : α),
    P ≡{n}≡ Q → f P ≡{n}≡ f Q

theorem contractive_nonexpansive {α : Type u} {β : Type v} [OFE α] [OFE β] {f : α → β}
    (h : Contractive f) : Nonexpansive f := by
  intro n P Q heq
  apply h
  intro m hlt
  exact dist_mono (Nat.le_of_lt hlt) heq

def fixpointChain {α : Type u} [COFE α] [Inhabited α] (f : α → α) (h : Contractive f) :
    Chain α where
  car n := Nat.repeat f (n + 1) default
  cauchy {n i} hi := by
    induction n generalizing i with
    | zero =>
      apply h
      intro m hl
      exfalso; omega
    | succ n ih =>
      cases i with
      | zero => exfalso; omega
      | succ i =>
        apply h
        intro m hl
        apply dist_mono (Nat.le_of_lt_succ hl)
        apply ih
        omega

def fixpoint {α : Type u} [COFE α] [Inhabited α] (f : α → α) (h : Contractive f) : α :=
  compl (fixpointChain f h)

theorem fixpoint_unfold {α : Type u} [COFE α] [Inhabited α] (f : α → α) (h : Contractive f) :
    fixpoint f h = f (fixpoint f h) := by
  apply eq_of_dist
  intro n
  apply dist_trans (conv n (fixpointChain f h))
  cases n with
  | zero =>
    apply h
    intro m hl
    exfalso; omega
  | succ n =>
    apply h
    intro m hl
    apply dist_trans ((fixpointChain f h).cauchy (Nat.le_of_lt_succ hl))
    exact dist_symm (conv m _)

theorem fixpoint_ind {X Y : Type} {f : (X → UPred M) → (X → UPred M)}
    (hf : Contractive f)
    (A B : (X → UPred M) → Y → UPred M)
    (hA : ∀ (W1 W2 : X → UPred M) (y : Y) (n : Nat) (x : ValidAt M n),
      W1 ≡{n}≡ W2 → A W1 y n x → A W2 y n x)
    (hB : ∀ (W1 W2 : X → UPred M) (y : Y) (n : Nat) (x : ValidAt M n),
      W1 ≡{n}≡ W2 → B W1 y n x → B W2 y n x)
    (hbase : ∀ y, A (fun _ => Falseₕ) y ⊢ B (fun _ => Falseₕ) y)
    (hstep : ∀ W, (∀ y, A W y ⊢ B W y) → ∀ y, A (f W) y ⊢ B (f W) y) :
    ∀ y, A (fixpoint f hf) y ⊢ B (fixpoint f hf) y := by
  have happrox : ∀ (n : Nat) (y : Y),
      A ((fixpointChain f hf).car n) y ⊢ B ((fixpointChain f hf).car n) y := by
    intro n
    induction n with
    | zero => exact hstep _ hbase
    | succ n ih => exact hstep _ ih
  intro y n x hk
  have hagree : fixpoint f hf ≡{n}≡ (fixpointChain f hf).car n := conv n _
  exact hB _ _ y n x (dist_symm hagree)
    (happrox n y n x (hA _ _ y n x hagree hk))

theorem fixpoint_mono {X : Type} {f g : (X → UPred M) → (X → UPred M)}
    (hf : Contractive f) (hg : Contractive g)
    (h : ∀ W1 W2 : X → UPred M, (∀ x, W1 x ⊢ W2 x) → ∀ x, f W1 x ⊢ g W2 x) :
    ∀ x, fixpoint f hf x ⊢ fixpoint g hg x := by
  have happrox : ∀ (n : Nat) (x : X),
      (fixpointChain f hf).car n x ⊢ (fixpointChain g hg).car n x := by
    intro n
    induction n with
    | zero => exact h _ _ (fun _ => entails_refl)
    | succ n ih => exact h _ _ ih
  intro x n a hk m hm
  exact happrox m x m (a.le hm) (hk m hm)

end

end Indirection.Iris

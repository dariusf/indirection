module

public import Indirection.Base.Knot

@[expose] public section

/-! # Fixed points of contractive functions -/

namespace Indirection

open Generic

section
variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

/-! ### Contractivity -/

/-- `f` is contractive if, to decide whether `f P x` holds at a world `k`, it only looks at `P` at worlds of lower level than `k`.

A typical example is a recursive definition whose recursive occurrences are all under `▷`.

* `fun X x => R x ∧ₕ ▷ X x` is contractive: `▷ X x` at `k` only asks about `X` at lower levels.
* `fun X x => R x ∧ₕ X x` is not contractive.

How is the informal notion of "looks at" expressed?
Formally, `f` is contractive if, assuming (arbitrary arguments of `f`) `P` and `Q` agree below `k`, `f P` and `f Q` agree at `k`.
This means that the function does not depend on its argument at the level of `k` or above. -/
def Contractive {X : Type} (f : (X → HPred M) → (X → HPred M)) : Prop :=
  ∀ (P Q : X → HPred M), ∀ k : Knot M,
    (∀ x (k' : Knot M), k'.level < k.level → (P x k' ↔ Q x k')) →
    ∀ x, f P x k ↔ f Q x k

/-- Unlike a contractive function, a nonexpansive function may look at `P` at `k`'s level.

* `fun X x => R x ∧ₕ X x` is nonexpansive but not contractive
* `fun X x => R x ∧ₕ ▷ X x` is nonexpansive, as every contractive function is nonexpansive (`contractive_nonexpansive`).
* `fun X x => prop (∀ k, X x k)` is not nonexpansive: it asks about `X` at every level, including those above `k`. -/
def Nonexpansive {X : Type} (f : (X → HPred M) → (X → HPred M)) : Prop :=
  ∀ (P Q : X → HPred M), ∀ k : Knot M,
    (∀ x (k' : Knot M), k'.level ≤ k.level → (P x k' ↔ Q x k')) → ∀ x, f P x k ↔ f Q x k

theorem contractive_nonexpansive {X : Type} {f : (X → HPred M) → (X → HPred M)}
    (h : Contractive f) : Nonexpansive f := by
  intro P Q k heq
  apply h
  intro x k' hlt
  exact heq x k' (Nat.le_of_lt hlt)

/-! ### Iterative approximation -/

def fixpoint' {X : Type} (f : (X → HPred M) → (X → HPred M)) : Nat → X → HPred M
  | 0 => f (fun _ => Falseₕ)
  | n + 1 => f (fixpoint' f n)

theorem fixpoint'_unage {X : Type} {f : (X → HPred M) → (X → HPred M)} (h : Contractive f) :
    ∀ (n m : Nat) (x : X) (k : Knot M), n ≥ k.level → m ≥ k.level →
      (fixpoint' f n x k ↔ fixpoint' f m x k) := by
  intro n m x k hn hm
  generalize hs : k.level = s
  induction s using Nat.strongRecOn generalizing n m x k with
  | _ s ih =>
    let innerP (i : Nat) : X → HPred M := match i with
      | 0 => fun _ => Falseₕ
      | i' + 1 => fixpoint' f i'
    have h_unfold (i : Nat) : fixpoint' f i = f (innerP i) := by
      cases i <;> rfl
    rw [h_unfold n, h_unfold m]
    apply h (innerP n) (innerP m) k ?_ x
    intro x' k' hl
    have h_lt : k'.level < s := by omega
    cases n with
    | zero => exfalso; omega
    | succ n' =>
      cases m with
      | zero => exfalso; omega
      | succ m' =>
        dsimp only [innerP]
        apply ih k'.level h_lt n' m' x' k'
        · omega
        · omega
        · rfl

/-! ### The fixed point -/

def fixpoint {X : Type} (f : (X → HPred M) → (X → HPred M)) (h : Contractive f) (x : X) : HPred M :=
  ⟨fun k => fixpoint' f k.level x k,
    hereditary_of_age_kext
      (fun k k' hage hk => by
        have hle : k'.level ≤ k.level := by have := age_level hage; omega
        exact (fixpoint'_unage h k.level k'.level x k' hle (Nat.le_refl _)).mp
          (hpred_age (fixpoint' f k.level x) hage hk))
      (fun k k' hext hk => by
        rw [kext_level hext]
        exact hpred_kext (fixpoint' f k.level x) hext hk)⟩

/-- The fixed-point equation -/
theorem fixpoint_unfold {X : Type} (f : (X → HPred M) → (X → HPred M)) (h : Contractive f) :
    fixpoint f h = f (fixpoint f h) := by
  funext x
  apply Subtype.ext
  funext k
  apply propext
  show fixpoint' f k.level x k ↔ _
  match hk : k.level with
  | 0 =>
    simp only [fixpoint']
    apply h (fun _ => Falseₕ) (fixpoint f h) k ?_ x
    intro x' k' hl
    omega
  | s' + 1 =>
    simp only [fixpoint']
    apply h (fixpoint' f s') (fixpoint f h) k ?_ x
    intro x' k' hl
    show fixpoint' f s' x' k' ↔ fixpoint' f k'.level x' k'
    apply fixpoint'_unage h s' k'.level x' k'
    · omega
    · exact Nat.le_refl _

/-! ### Fixed-point induction -/

theorem fixpoint_ind {X Y : Type} {f : (X → HPred M) → (X → HPred M)}
    (hf : Contractive f)
    (A B : (X → HPred M) → Y → HPred M)
    (hA : ∀ (W1 W2 : X → HPred M) (y : Y) (k : Knot M),
      (∀ x (k' : Knot M), k'.level ≤ k.level → (W1 x k' ↔ W2 x k')) → A W1 y k → A W2 y k)
    (hB : ∀ (W1 W2 : X → HPred M) (y : Y) (k : Knot M),
      (∀ x (k' : Knot M), k'.level ≤ k.level → (W1 x k' ↔ W2 x k')) → B W1 y k → B W2 y k)
    (hbase : ∀ y, A (fun _ => Falseₕ) y ⊢ B (fun _ => Falseₕ) y)
    (hstep : ∀ W, (∀ y, A W y ⊢ B W y) → ∀ y, A (f W) y ⊢ B (f W) y) :
    ∀ y, A (fixpoint f hf) y ⊢ B (fixpoint f hf) y := by
  have happrox : ∀ (n : Nat) (y : Y), A (fixpoint' f n) y ⊢ B (fixpoint' f n) y := by
    intro n
    induction n with
    | zero => exact hstep _ hbase
    | succ n ih => exact hstep _ ih
  intro y k hk
  have hagree : ∀ x (k' : Knot M), k'.level ≤ k.level →
      (fixpoint f hf x k' ↔ fixpoint' f (k.level + 1) x k') := by
    intro x k' hle
    exact fixpoint'_unage hf k'.level (k.level + 1) x k' (Nat.le_refl _) (by omega)
  exact hB _ _ y k (fun x k' hle => (hagree x k' hle).symm)
    (happrox (k.level + 1) y k (hA _ _ y k hagree hk))

theorem fixpoint_mono {X : Type} {f g : (X → HPred M) → (X → HPred M)}
    (hf : Contractive f) (hg : Contractive g)
    (h : ∀ W1 W2 : X → HPred M, (∀ x, W1 x ⊢ W2 x) → ∀ x, f W1 x ⊢ g W2 x) :
    ∀ x, fixpoint f hf x ⊢ fixpoint g hg x := by
  have happrox : ∀ (n : Nat) (x : X), fixpoint' f n x ⊢ fixpoint' g n x := by
    intro n
    induction n with
    | zero => exact h _ _ (fun _ => entails_refl)
    | succ n ih => exact h _ _ ih
  intro x k hk
  exact happrox k.level x k hk

end

end Indirection

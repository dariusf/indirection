module

public import Indirection.Theory.CofeSolver.Solver
public import Indirection.Theory.CofeSolver.Model
public import Indirection.Theory.Canonicity.Knot

@[expose] public section

namespace Indirection.Cofe

variable (G : Type → Type) [Functor G] [LawfulFunctor G]

abbrev SPred : Type := Tower (predFunctor G)

abbrev SWorld : Type := World G (SPred G)

def stratify (n : Nat) (p : SWorld G → Prop) : Trunc n (SPred G) :=
  Quot.mk _ (roll (predFunctor G) p)

def unstratify (n : Nat) : Trunc n (SPred G) → SWorld G → Prop :=
  Quot.lift (fun t w => w.1 < n ∧ unroll (predFunctor G) t w) fun _ _ h => funext fun w =>
    propext (and_congr_right fun hw => (unroll (predFunctor G)).ne (h w.1 hw) w (Nat.le_refl _))

theorem stratify_unstratify (n : Nat) (q : Trunc n (SPred G)) :
    stratify G n (unstratify G n q) = q := by
  induction q using Quot.ind with
  | mk t =>
    apply Quot.sound
    intro m hm
    have h := (roll (predFunctor G)).ne (n := m)
      (x := fun w => w.1 < n ∧ unroll (predFunctor G) t w) (y := unroll (predFunctor G) t)
      fun w hw => and_iff_right (Nat.lt_of_le_of_lt hw hm)
    rw [roll_unroll] at h
    exact h

theorem unstratify_stratify (n : Nat) (p : SWorld G → Prop) :
    unstratify G n (stratify G n p) = fun w => w.1 < n ∧ p w := by
  funext w
  exact congrArg (w.1 < n ∧ ·) (congrFun (unroll_roll (predFunctor G) p) w)

def towerModel : KnotModel G where
  K := SWorld G
  squash p := ⟨p.1, stratify G p.1 <$> p.2⟩
  unsquash w := (w.1, unstratify G w.1 <$> w.2)
  squash_unsquash w := by
    obtain ⟨n, x⟩ := w
    have h : stratify G n ∘ unstratify G n = id := funext (stratify_unstratify G n)
    show (⟨n, stratify G n <$> unstratify G n <$> x⟩ : SWorld G) = ⟨n, x⟩
    rw [← comp_map, h, id_map]
  unsquash_squash n x := by
    have h : unstratify G n ∘ stratify G n = fun p w => w.1 < n ∧ p w :=
      funext (unstratify_stratify G n)
    show (n, unstratify G n <$> stratify G n <$> x) = (n, (fun p w => w.1 < n ∧ p w) <$> x)
    rw [← comp_map, h]

end Indirection.Cofe

namespace Indirection

open Generic

def towerModel_canonical (M : Type → Type) [∀ P, URA (M P)] [RAFunctor M] :
    KnotModel.Iso (Cofe.towerModel (Res M)) (knotModel M) :=
  KnotModel.iso _ _

end Indirection

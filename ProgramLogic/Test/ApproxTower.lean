module

public import Indirection.ProgramLogic.Logic.GHeapWorld

@[expose] public section

open Indirection

namespace Indirection.Generic

variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

def Consistent : (n : Nat) → RawPredAt M n → Prop
  | 0,     _ => True
  | 1,     _ => True
  | n + 2, p => Consistent (n + 1) p.1 ∧
      ∀ φ : Res M (RawPredAt M (n + 1)), p.2 φ → p.1.2 (Res.map Prod.fst φ)

theorem Consistent.step {n : Nat} {p : RawPredAt M (n + 1)} (h : Consistent (n + 1) p) :
    Consistent n p.1 := by
  cases n with | zero => exact True.intro | succ n => exact h.1

theorem Consistent.boundary {n : Nat} {p : RawPredAt M (n + 2)} (h : Consistent (n + 2) p)
    (φ : Res M (RawPredAt M (n + 1))) :
    p.2 φ → p.1.2 (Res.map Prod.fst φ) := h.2 φ

end Indirection.Generic

/-! ## The "guppy" approximation tower -/

namespace ApproxTower

section
variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

structure PredLayer (M : Type → Type) [∀ P, RA (M P)] [RAFunctor M] (T : Type) where
  prev : T
  hprop : GHeap M T → Prop

structure Stage (M : Type → Type) [∀ P, RA (M P)] [RAFunctor M] where
  carrier : Type
  pf : PredLayer M carrier → Prop

def base : Stage M := ⟨PUnit, fun _ => True⟩

def step (s : Stage M) : Stage M :=
  { carrier := { x : PredLayer M s.carrier // s.pf x }
    pf := fun nx => ∀ k : GHeap M { x : PredLayer M s.carrier // s.pf x },
      nx.hprop k → nx.prev.val.hprop (k.map (fun x => x.val.prev)) }

def tower : ℕ → Stage M
  | 0     => base
  | n + 1 => step (tower n)

abbrev carrier (n : ℕ) : Type := (tower (M := M) n).carrier

def toPredAt : (n : ℕ) → carrier (M := M) n → RawPredAt M n
  | 0,     _ => ⟨⟩
  | n + 1, x =>
    ( toPredAt n x.val.prev
    , fun ψ : Res (GHeap M) (RawPredAt M n) => ∃ χ : GHeap M (carrier (M := M) n),
        χ.map (toPredAt n) = ψ.val ∧ x.val.hprop χ )

theorem pf_iff_boundary {n : ℕ} (nx : PredLayer M (carrier (M := M) (n + 1))) :
    (tower (M := M) (n + 1)).pf nx ↔
      ∀ k : GHeap M (carrier (M := M) (n + 1)),
        nx.hprop k → nx.prev.val.hprop (k.map (fun x => x.val.prev)) :=
  Iff.rfl

theorem toPredAt_consistent : (n : ℕ) → (x : carrier (M := M) n) →
    Generic.Consistent n (toPredAt n x)
  | 0,     _ => True.intro
  | 1,     _ => True.intro
  | n + 2, x => by
    refine ⟨toPredAt_consistent (n + 1) x.val.prev, ?_⟩
    intro φ hφ
    obtain ⟨χ, hχeq, hχ⟩ := hφ
    refine ⟨_, ?_, x.property χ hχ⟩
    calc RAMap.map (toPredAt n) (RAMap.map (fun y => y.val.prev) χ)
        = RAMap.map (toPredAt n ∘ fun y => y.val.prev) χ := (RAMap.map_comp _ _ χ).symm
      _ = RAMap.map (Prod.fst ∘ toPredAt (n + 1)) χ := rfl
      _ = RAMap.map Prod.fst (RAMap.map (toPredAt (n + 1)) χ) := RAMap.map_comp _ _ χ
      _ = RAMap.map Prod.fst φ.val := congrArg _ hχeq

end

end ApproxTower

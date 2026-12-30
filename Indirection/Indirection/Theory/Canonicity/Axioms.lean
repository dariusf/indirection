module

@[expose] public section

namespace Indirection

structure KnotModel (F : Type → Type) [Functor F] where
  K : Type
  squash : Nat × F (K → Prop) → K
  unsquash : K → Nat × F (K → Prop)
  squash_unsquash : ∀ k, squash (unsquash k) = k
  unsquash_squash : ∀ n x,
    unsquash (squash (n, x)) = (n, (fun p k => (unsquash k).1 < n ∧ p k) <$> x)

namespace KnotModel

variable {F : Type → Type} [Functor F]

def level (A : KnotModel F) (k : A.K) : Nat := (A.unsquash k).1

def approx (A : KnotModel F) (n : Nat) (p : A.K → Prop) : A.K → Prop :=
  fun k => A.level k < n ∧ p k

def age1 (A : KnotModel F) (k : A.K) : Option A.K :=
  match A.unsquash k with
  | (0, _) => none
  | (n + 1, x) => some (A.squash (n, x))

structure Iso (A B : KnotModel F) where
  f : A.K → B.K
  g : B.K → A.K
  g_f : ∀ k, g (f k) = k
  f_g : ∀ k, f (g k) = k
  f_unsquash : ∀ k, B.unsquash (f k) = ((A.unsquash k).1, (· ∘ g) <$> (A.unsquash k).2)
  g_unsquash : ∀ k, A.unsquash (g k) = ((B.unsquash k).1, (· ∘ f) <$> (B.unsquash k).2)
  f_squash : ∀ n x, f (A.squash (n, x)) = B.squash (n, (· ∘ g) <$> x)
  g_squash : ∀ n x, g (B.squash (n, x)) = A.squash (n, (· ∘ f) <$> x)

end KnotModel

end Indirection

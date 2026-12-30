module

public import Indirection.Theory.Canonicity.Axioms

@[expose] public section

namespace Indirection

namespace KnotModel

variable {F : Type → Type} [Functor F]

theorem Iso.age1 {A B : KnotModel F} (i : Iso A B) (k : A.K) :
    (A.age1 k).map i.f = B.age1 (i.f k) := by
  unfold KnotModel.age1
  rw [i.f_unsquash]
  obtain ⟨n, x⟩ := A.unsquash k
  cases n with
  | zero => rfl
  | succ n => exact congrArg some (i.f_squash n x)

theorem approx_unsquash (A : KnotModel F) (k : A.K) :
    A.approx (A.level k) <$> (A.unsquash k).2 = (A.unsquash k).2 := by
  have h := A.unsquash_squash (A.unsquash k).1 (A.unsquash k).2
  rw [A.squash_unsquash] at h
  exact (congrArg Prod.snd h).symm

variable [LawfulFunctor F]

theorem squash_approx (A : KnotModel F) (n : Nat) (x : F (A.K → Prop)) :
    A.squash (n, A.approx n <$> x) = A.squash (n, x) := by
  have h : A.unsquash (A.squash (n, A.approx n <$> x)) = A.unsquash (A.squash (n, x)) := by
    simp only [A.unsquash_squash, approx, level, Functor.map_map, and_self_left]
  rw [← A.squash_unsquash (A.squash (n, A.approx n <$> x)), h, A.squash_unsquash]

theorem squash_congr (A : KnotModel F) {P : Type} {n : Nat} {f1 f2 : P → A.K → Prop} (x : F P)
    (h : ∀ p k, A.level k < n → f1 p k = f2 p k) :
    A.squash (n, f1 <$> x) = A.squash (n, f2 <$> x) := by
  rw [← A.squash_approx n (f1 <$> x), ← A.squash_approx n (f2 <$> x),
    Functor.map_map, Functor.map_map]
  congr 3
  funext p k
  exact propext (and_congr_right fun hk => (h p k hk).to_iff)

def fwd (A B : KnotModel F) (k : A.K) : B.K :=
  B.squash (A.level k,
    (fun p k2 => ∃ _ : B.level k2 < A.level k, p (fwd B A k2)) <$> (A.unsquash k).2)
termination_by A.level k

theorem fwd_eq (A B : KnotModel F) (k : A.K) :
    fwd A B k = B.squash (A.level k, (· ∘ fwd B A) <$> (A.unsquash k).2) := by
  rw [fwd]
  apply squash_congr
  intro p k2 hk
  exact propext (exists_prop_of_true hk)

theorem level_fwd (A B : KnotModel F) (k : A.K) :
    B.level (fwd A B k) = A.level k := by
  rw [fwd_eq, level, B.unsquash_squash]

theorem approx_fwd (A B : KnotModel F) (n : Nat) (x : F (A.K → Prop)) :
    B.approx n <$> (· ∘ fwd B A) <$> x = (· ∘ fwd B A) <$> A.approx n <$> x := by
  simp only [Functor.map_map, approx, Function.comp_def, level_fwd]
  rfl

theorem unsquash_fwd (A B : KnotModel F) (k : A.K) :
    B.unsquash (fwd A B k) = (A.level k, (· ∘ fwd B A) <$> (A.unsquash k).2) := by
  rw [fwd_eq, B.unsquash_squash]
  change (_, B.approx _ <$> _) = _
  rw [approx_fwd, approx_unsquash]

theorem fwd_squash (A B : KnotModel F) (n : Nat) (x : F (A.K → Prop)) :
    fwd A B (A.squash (n, x)) = B.squash (n, (· ∘ fwd B A) <$> x) := by
  rw [fwd_eq, level, A.unsquash_squash]
  change B.squash (n, _ <$> A.approx n <$> x) = _
  rw [← approx_fwd, squash_approx]

theorem fwd_fwd (A B : KnotModel F) (k : A.K) :
    fwd B A (fwd A B k) = k := by
  induction h : A.level k using Nat.strongRecOn generalizing k with
  | ind n ih =>
    rw [fwd_eq B A, level_fwd, unsquash_fwd, Functor.map_map]
    calc
      _ = A.squash (A.level k, id <$> (A.unsquash k).2) := by
        apply squash_congr
        intro p k2 hk
        exact congrArg p (ih _ (h ▸ hk) k2 rfl)
      _ = k := by
        rw [id_map]
        exact A.squash_unsquash k

def iso (A B : KnotModel F) : Iso A B where
  f := fwd A B
  g := fwd B A
  g_f := fwd_fwd A B
  f_g := fwd_fwd B A
  f_unsquash := unsquash_fwd A B
  g_unsquash := unsquash_fwd B A
  f_squash := fwd_squash A B
  g_squash := fwd_squash B A

end KnotModel

end Indirection

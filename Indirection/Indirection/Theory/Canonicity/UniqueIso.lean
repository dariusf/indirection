module

public import Indirection.Theory.Canonicity.Unique

@[expose] public section

namespace Indirection

namespace KnotModel

variable {F : Type → Type} [Functor F] [LawfulFunctor F] {A B : KnotModel F}

def Iso.symm (i : Iso A B) : Iso B A where
  f := i.g
  g := i.f
  g_f := i.f_g
  f_g := i.g_f
  f_unsquash := i.g_unsquash
  g_unsquash := i.f_unsquash
  f_squash := i.g_squash
  g_squash := i.f_squash

theorem Iso.f_eq_fwd (i : Iso A B) (k : A.K) :
    i.f k = fwd A B k := by
  induction h : A.level k using Nat.strongRecOn generalizing A B k with
  | ind n ih =>
    rw [← B.squash_unsquash (i.f k), i.f_unsquash, fwd_eq]
    apply squash_congr
    intro p k2 hk
    exact congrArg p (ih _ (h ▸ hk) i.symm k2 rfl)

theorem Iso.unique (i1 i2 : Iso A B) :
    i1 = i2 := by
  have h1 : i1.f = i2.f := funext fun k => (i1.f_eq_fwd k).trans (i2.f_eq_fwd k).symm
  have h2 : i1.g = i2.g :=
    funext fun k => (i1.symm.f_eq_fwd k).trans (i2.symm.f_eq_fwd k).symm
  obtain ⟨f1, g1, _, _, _, _, _, _⟩ := i1
  obtain ⟨f2, g2, _, _, _, _, _, _⟩ := i2
  obtain rfl : f1 = f2 := h1
  obtain rfl : g1 = g2 := h2
  rfl

end KnotModel

end Indirection

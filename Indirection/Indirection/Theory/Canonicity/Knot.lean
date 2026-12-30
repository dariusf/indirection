module

public import Indirection.Base.Knot
public import Indirection.Theory.Canonicity.Unique

@[expose] public section

namespace Indirection

open Generic

variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

instance : Functor (Res M) where
  map := Res.map

instance : LawfulFunctor (Res M) where
  map_const := rfl
  id_map x := Subtype.ext (congrFun RAFunctor.map_id x.val)
  comp_map f g x := Subtype.ext (congrFun (RAFunctor.map_comp g f) x.val)

variable (M) in
def knotModel : KnotModel (Res M) where
  K := Knot M
  squash p := Knot.ofSigmaRes ⟨p.1, stratify p.1 <$> p.2⟩
  unsquash k := (k.level, unstratify k.level <$> k.toSigmaRes.2)
  squash_unsquash k := by
    apply Knot.mk'_congr
    change (RAFunctor.map (stratify k.level) ∘ RAFunctor.map (unstratify k.level)) k.resource = _
    rw [← RAFunctor.map_comp]
    calc
      _ = RAFunctor.map id k.resource := by
        congr 1
        funext p
        exact stratify_unstratify k.level p
      _ = k.resource := congrFun RAFunctor.map_id k.resource
  unsquash_squash n x := by
    apply congrArg (Prod.mk n)
    apply Subtype.ext
    change (RAFunctor.map (unstratify n) ∘ RAFunctor.map (stratify n)) x.val = RAFunctor.map _ x.val
    rw [← RAFunctor.map_comp, ← approx_unstratify_stratify]
    congr 1
    funext P k
    by_cases h : k.level < n <;> simp [approx, h]

theorem knotModel_age1 (k : Knot M) :
    (knotModel M).age1 k = age1 k := by
  obtain ⟨⟨n, φ⟩, hv⟩ := k
  cases n with
  | zero => rfl
  | succ n =>
    apply congrArg some
    apply Knot.mk'_congr
    change (RAFunctor.map (stratify n) ∘ RAFunctor.map (unstratify (n + 1))) φ = _
    rw [← RAFunctor.map_comp]
    congr 1
    funext p
    exact congrArg Prod.fst (stratify_unstratify (n + 1) p)

def knot_canonical (A : KnotModel (Res M)) : KnotModel.Iso A (knotModel M) :=
  KnotModel.iso A (knotModel M)

end Indirection

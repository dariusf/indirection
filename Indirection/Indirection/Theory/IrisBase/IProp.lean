module

public import Indirection.Theory.IrisBase.Solver
public import Indirection.Theory.IrisBase.UPred

@[expose] public section

namespace Indirection.Iris

structure URFunctor where
  obj : COFEObj → COFEObj → Type
  [ucmra : ∀ A B, UCMRA (obj A B)]
  map : {A1 A2 B1 B2 : COFEObj} → (A2 -n> A1) → (B1 -n> B2) → (obj A1 B1 -n> obj A2 B2)
  map_id : ∀ {A B : COFEObj} (x : obj A B), map Hom.id Hom.id x = x
  map_comp : ∀ {A1 A2 A3 B1 B2 B3 : COFEObj}
    (f : A3 -n> A2) (g : A2 -n> A1) (h : B1 -n> B2) (k : B2 -n> B3) (x : obj A1 B1),
    map (g.comp f) (k.comp h) x = map f k (map g h x)
  map_contractive : ∀ {A1 A2 B1 B2 : COFEObj} {n : Nat} {f1 f2 : A2 -n> A1} {g1 g2 : B1 -n> B2},
    (∀ m, m < n → ∀ a, f1 a ≡{m}≡ f2 a) →
    (∀ m, m < n → ∀ b, g1 b ≡{m}≡ g2 b) →
    ∀ x, map f1 g1 x ≡{n}≡ map f2 g2 x
  map_op : ∀ {A1 A2 B1 B2 : COFEObj} (f : A2 -n> A1) (g : B1 -n> B2) (x y : obj A1 B1),
    map f g (x ⬝ y) = map f g x ⬝ map f g y
  map_validN : ∀ {A1 A2 B1 B2 : COFEObj} (f : A2 -n> A1) (g : B1 -n> B2) {n : Nat} {x : obj A1 B1},
    ✓{n} x → ✓{n} (map f g x)
  map_pcore : ∀ {A1 A2 B1 B2 : COFEObj} (f : A2 -n> A1) (g : B1 -n> B2) (x : obj A1 B1),
    CMRA.pcore (map f g x) = (CMRA.pcore x).map (map f g)

instance (R : URFunctor) (A B : COFEObj) : UCMRA (R.obj A B) := R.ucmra A B

def UPred.map {M1 M2 : Type} [UCMRA M1] [UCMRA M2] (h : M1 -n> M2)
    (map_op : ∀ x y, h (x ⬝ y) = h x ⬝ h y)
    (map_validN : ∀ {n x}, ✓{n} x → ✓{n} (h x)) :
    UPred M2 -n> UPred M1 where
  toFun P := {
    holds := fun n x => P n ⟨h x.val, map_validN x.property⟩
    mono := by
      intro n1 n2 x1 x2 h1 ⟨z, h2⟩ h3
      apply P.mono h1 _ h3
      exists h z
      rw [← map_op]
      exact h.ne h2 }
  ne h1 m x hm hx := h1 m (h x) hm (map_validN hx)

@[reducible] def upredFunctor (R : URFunctor) : OFunctor where
  obj A B := ⟨UPred (R.obj B A)⟩
  map f g := UPred.map (R.map g f) (R.map_op g f) (R.map_validN g f)
  map_id P := by
    apply UPred.ext
    intro n x
    simp only [UPred.map, R.map_id]
  map_comp f g h k P := by
    apply UPred.ext
    intro n x
    simp only [UPred.map, R.map_comp]
  map_contractive h1 h2 P m x hm hx := by
    have h := dist_mono hm (R.map_contractive h2 h1 x)
    exact ⟨fun hp => P.ne hp h, fun hp => P.ne hp (dist_symm h)⟩
  inhabitant := {
    holds := fun _ _ => True
    mono := fun h _ _ => h }

abbrev IPre (R : URFunctor) : COFEObj := towerObj (upredFunctor R)

abbrev IProp (R : URFunctor) : Type := UPred (R.obj (IPre R) (IPre R))

namespace IProp

variable {R : URFunctor}

def fold : IProp R -n> IPre R := roll (upredFunctor R)

def unfold : IPre R -n> IProp R := unroll (upredFunctor R)

theorem unfold_fold (P : IProp R) :
    unfold (fold P) = P := by
  exact unroll_roll (upredFunctor R) P

theorem fold_unfold (P : IPre R) :
    fold (unfold P) = P := by
  exact roll_unroll (upredFunctor R) P

end IProp

end Indirection.Iris

module

@[expose] public section

namespace Indirection.Iris

universe u

class OFE (α : Type u) where
  dist : Nat → α → α → Prop
  dist_refl : ∀ n x, dist n x x
  dist_symm : ∀ {n x y}, dist n x y → dist n y x
  dist_trans : ∀ {n x y z}, dist n x y → dist n y z → dist n x z
  dist_mono : ∀ {n m x y}, m ≤ n → dist n x y → dist m x y
  eq_of_dist : ∀ {x y}, (∀ n, dist n x y) → x = y

scoped notation:50 x:51 " ≡{" n "}≡ " y:51 => OFE.dist n x y

export OFE (dist_refl dist_symm dist_trans dist_mono eq_of_dist)

structure Chain (α : Type u) [OFE α] where
  car : Nat → α
  cauchy : ∀ {n i}, n ≤ i → car i ≡{n}≡ car n

class COFE (α : Type u) extends OFE α where
  compl : Chain α → α
  conv : ∀ n c, compl c ≡{n}≡ c.car n

export COFE (compl conv)

structure Hom (α β : Type u) [OFE α] [OFE β] where
  toFun : α → β
  ne : ∀ {n x y}, x ≡{n}≡ y → toFun x ≡{n}≡ toFun y

infixr:25 " -n> " => Hom

namespace Hom

variable {α β γ : Type u} [OFE α] [OFE β] [OFE γ]

instance : CoeFun (α -n> β) (fun _ => α → β) := ⟨toFun⟩

theorem ext {f g : α -n> β}
    (h : ∀ x, f x = g x) :
    f = g := by
  cases f
  cases g
  congr
  exact funext h

def id : α -n> α := ⟨fun x => x, fun h => h⟩

def comp (g : β -n> γ) (f : α -n> β) : α -n> γ := ⟨fun x => g (f x), fun h => g.ne (f.ne h)⟩

def const (b : β) : α -n> β := ⟨fun _ => b, fun _ => dist_refl _ _⟩

end Hom

def Chain.map {α β : Type u} [OFE α] [OFE β] (f : α -n> β) (c : Chain α) : Chain β :=
  ⟨fun n => f (c.car n), fun h => f.ne (c.cauchy h)⟩

instance : COFE Unit where
  dist _ _ _ := True
  dist_refl _ _ := trivial
  dist_symm _ := trivial
  dist_trans _ _ := trivial
  dist_mono _ _ := trivial
  eq_of_dist _ := rfl
  compl _ := ()
  conv _ _ := trivial

structure COFEObj where
  carrier : Type
  [cofe : COFE carrier]

instance : CoeSort COFEObj Type := ⟨COFEObj.carrier⟩

instance (A : COFEObj) : COFE A := A.cofe

def unitObj : COFEObj := ⟨Unit⟩

structure OFunctor where
  obj : COFEObj → COFEObj → COFEObj
  map : {A1 A2 B1 B2 : COFEObj} → (A2 -n> A1) → (B1 -n> B2) → (obj A1 B1 -n> obj A2 B2)
  map_id : ∀ {A B : COFEObj} (x : obj A B), map Hom.id Hom.id x = x
  map_comp : ∀ {A1 A2 A3 B1 B2 B3 : COFEObj}
    (f : A3 -n> A2) (g : A2 -n> A1) (h : B1 -n> B2) (k : B2 -n> B3) (x : obj A1 B1),
    map (g.comp f) (k.comp h) x = map f k (map g h x)
  map_contractive : ∀ {A1 A2 B1 B2 : COFEObj} {n : Nat} {f1 f2 : A2 -n> A1} {g1 g2 : B1 -n> B2},
    (∀ m, m < n → ∀ a, f1 a ≡{m}≡ f2 a) →
    (∀ m, m < n → ∀ b, g1 b ≡{m}≡ g2 b) →
    ∀ x, map f1 g1 x ≡{n}≡ map f2 g2 x
  inhabitant : obj unitObj unitObj

end Indirection.Iris

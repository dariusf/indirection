module

public import Indirection.Theory.CofeSolver.OFE

@[expose] public section

namespace Indirection.Cofe

def Trunc (n : Nat) (α : Type) [OFE α] : Type :=
  Quot fun x y : α => ∀ m, m < n → x ≡{m}≡ y

namespace Trunc

variable {α β γ : Type} [OFE α] [OFE β] [OFE γ]

def map (n : Nat) (f : α -n> β) : Trunc n α → Trunc n β :=
  Quot.lift (fun x => Quot.mk _ (f x)) fun _ _ h => Quot.sound fun m hm => f.ne (h m hm)

theorem map_id (n : Nat) :
    map n (Hom.id : α -n> α) = id := by
  funext x
  induction x using Quot.ind
  rfl

theorem map_comp (n : Nat) (g : β -n> γ) (f : α -n> β) :
    map n (g.comp f) = map n g ∘ map n f := by
  funext x
  induction x using Quot.ind
  rfl

theorem map_congr {n : Nat} {f1 f2 : α -n> β}
    (h : ∀ m, m < n → ∀ x, f1 x ≡{m}≡ f2 x) :
    map n f1 = map n f2 := by
  funext x
  induction x using Quot.ind with
  | mk a => exact Quot.sound fun m hm => h m hm a

end Trunc

variable (G : Type → Type)

def World (α : Type) [OFE α] : Type := Σ n, G (Trunc n α)

def Pred (α : Type) [OFE α] : Type := World G α → Prop

instance (α : Type) [OFE α] : OFE (Pred G α) where
  dist n P1 P2 := ∀ w : World G α, w.1 ≤ n → (P1 w ↔ P2 w)
  dist_refl _ _ _ _ := Iff.rfl
  dist_symm h w hw := (h w hw).symm
  dist_trans h1 h2 w hw := (h1 w hw).trans (h2 w hw)
  dist_mono hm h w hw := h w (Nat.le_trans hw hm)
  eq_of_dist h := funext fun w => propext (h w.1 w (Nat.le_refl _))

instance (α : Type) [OFE α] : COFE (Pred G α) where
  compl c w := c.car w.1 w
  conv _ c w hw := (c.cauchy hw w (Nat.le_refl _)).symm

variable [Functor G] [LawfulFunctor G]

def predFunctor : OFunctor where
  obj A _ := ⟨Pred G A⟩
  map f _ := ⟨fun P w => P ⟨w.1, Trunc.map w.1 f <$> w.2⟩, fun h _ hw => h _ hw⟩
  map_id P := by
    funext w
    simp only [Trunc.map_id, id_map]
    rfl
  map_comp f g _ _ P := by
    funext w
    simp only [Trunc.map_comp, comp_map]
  map_contractive h _ P w hw := by
    simp only [Trunc.map_congr fun m hm => h m (Nat.lt_of_lt_of_le hm hw)]
  inhabitant _ := False

end Indirection.Cofe

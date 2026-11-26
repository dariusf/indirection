module

public import Indirection.ProgramLogic.RA.Const
public import Indirection.ProgramLogic.RA.Sum
public import Indirection.ProgramLogic.Logic.GHeapWorld
public import Indirection.Base.Own
import Mathlib.Data.Fintype.EquivFin

public section

open scoped SepLogic

namespace Indirection

/-! # Membership in the ambient resource -/

/-- Membership in the ambient resource.
`F` is part of the ambient resource `M`.

Heap cells are sums, like Datatypes à la carte.
This is unlike Iris' gFunctors, which is a list of functors, and where ghost names are a tuple of location and list index to pick the right one. -/
class InG (M F : Type → Type) [∀ P, RA (M P)] [∀ P, RA (F P)] [RAFunctor M] [RAFunctor F] where
  inj : {P : Type} → F P → M P
  inj_op : ∀ {P : Type} (a b : F P), inj (a ⬝ b) = inj a ⬝ inj b
  valid_inj : ∀ {P : Type} (a : F P), RA.valid (inj a) ↔ RA.valid a
  inj_injective : ∀ {P : Type} (a b : F P), inj a = inj b → a = b
  inj_frame_closed : ∀ {P : Type} (a : F P) (c : M P),
    RA.valid (inj a ⬝ c) → ∃ d, c = inj d
  map_inj : ∀ {P Q : Type} (f : P → Q) (a : F P),
    RAFunctor.map f (inj a) = inj (RAFunctor.map (M := F) f a)
  map_reflect : ∀ {P Q : Type} (f : P → Q) (a : M P) (b : F Q),
    RAFunctor.map f a = inj b → ∃ b1, a = inj b1
  pcore_inj : ∀ {P : Type} (a : F P),
    RA.pcore (inj a) = (RA.pcore a).map inj

/-- Base case -/
instance (priority := high) instInGHere {F : Type → Type} [∀ P, RA (F P)] [RAFunctor F] :
    InG F F where
  inj := id
  inj_op _ _ := rfl
  valid_inj _ := Iff.rfl
  inj_injective _ _ h := h
  inj_frame_closed _ c _ := ⟨c, rfl⟩
  map_inj _ _ := rfl
  map_reflect _ a _ _ := ⟨a, rfl⟩
  pcore_inj a := by
    show RA.pcore a = _
    cases RA.pcore a <;> rfl

@[instance_reducible]
def InG.trans {M N F : Type → Type} [∀ P, RA (M P)] [∀ P, RA (N P)] [∀ P, RA (F P)]
    [RAFunctor M] [RAFunctor N] [RAFunctor F] [InG M N] [InG N F] : InG M F where
  inj a := InG.inj (F := N) (InG.inj a)
  inj_op a b := by rw [InG.inj_op, InG.inj_op]
  valid_inj a := (InG.valid_inj _).trans (InG.valid_inj a)
  inj_injective a b h := InG.inj_injective a b (InG.inj_injective _ _ h)
  inj_frame_closed a c hv := by
    obtain ⟨d, rfl⟩ := InG.inj_frame_closed (F := N) _ c hv
    rw [← InG.inj_op, InG.valid_inj] at hv
    obtain ⟨d1, rfl⟩ := InG.inj_frame_closed a d hv
    exact ⟨d1, rfl⟩
  map_inj f a := by rw [InG.map_inj, InG.map_inj]
  map_reflect f a b h := by
    obtain ⟨b1, rfl⟩ := InG.map_reflect (F := N) f a _ h
    rw [InG.map_inj] at h
    obtain ⟨b2, rfl⟩ := InG.map_reflect f b1 b (InG.inj_injective _ _ h)
    exact ⟨b2, rfl⟩
  pcore_inj a := by
    rw [InG.pcore_inj, InG.pcore_inj, Option.map_map]
    rfl

instance instInGSumLeft {M1 M2 : Type → Type} [∀ P, RA (M1 P)] [∀ P, RA (M2 P)]
    [RAFunctor M1] [RAFunctor M2] : InG (RASumF M1 M2) M1 where
  inj a := .inl a
  inj_op _ _ := rfl
  valid_inj _ := Iff.rfl
  inj_injective a b h := by injection h
  inj_frame_closed a c hv := by
    cases c with
    | inl c => exact ⟨c, rfl⟩
    | inr c => exact hv.elim
    | bot => exact hv.elim
  map_inj _ _ := rfl
  map_reflect f a b h := by
    cases a with
    | inl a => exact ⟨a, rfl⟩
    | inr a => exact absurd h (by simp)
    | bot => exact absurd h (by simp)
  pcore_inj _ := rfl

instance (priority := low) instInGSumRight {M1 M2 : Type → Type}
    [∀ P, RA (M1 P)] [∀ P, RA (M2 P)] [RAFunctor M1] [RAFunctor M2] :
    InG (RASumF M1 M2) M2 where
  inj a := .inr a
  inj_op _ _ := rfl
  valid_inj _ := Iff.rfl
  inj_injective a b h := by injection h
  inj_frame_closed a c hv := by
    cases c with
    | inl c => exact hv.elim
    | inr c => exact ⟨c, rfl⟩
    | bot => exact hv.elim
  map_inj _ _ := rfl
  map_reflect f a b h := by
    cases a with
    | inl a => exact absurd h (by simp)
    | inr a => exact ⟨a, rfl⟩
    | bot => exact absurd h (by simp)
  pcore_inj _ := rfl

/-- Descend left. The default priority (vs low of the right instance makes it so the leftmost instance will be chosen if there is overlap). -/
instance instInGLeft {M1 M2 F : Type → Type} [∀ P, RA (M1 P)] [∀ P, RA (M2 P)] [∀ P, RA (F P)]
    [RAFunctor M1] [RAFunctor M2] [RAFunctor F] [InG M1 F] : InG (RASumF M1 M2) F :=
  InG.trans (N := M1)

/-- Descend right. -/
instance (priority := low) instInGRight {M1 M2 F : Type → Type}
    [∀ P, RA (M1 P)] [∀ P, RA (M2 P)] [∀ P, RA (F P)]
    [RAFunctor M1] [RAFunctor M2] [RAFunctor F] [InG M2 F] : InG (RASumF M1 M2) F :=
  InG.trans (N := M2)

section InGLemmas
variable {M F : Type → Type} [∀ P, RA (M P)] [∀ P, RA (F P)] [RAFunctor M] [RAFunctor F] [InG M F]

/-- Lifting of `inj_frame_closed` to `≼`. -/
theorem InG.inj_incl {P : Type} {a : F P} {c : M P}
    (hi : InG.inj a ≼ c)
    (hv : RA.valid c) :
    ∃ b, c = InG.inj b ∧ a ≼ b := by
  obtain ⟨d, rfl⟩ := hi
  obtain ⟨d1, rfl⟩ := InG.inj_frame_closed a d hv
  exact ⟨a ⬝ d1, (InG.inj_op a d1).symm, d1, rfl⟩

theorem InG.pcore_inj_eq_self {P : Type} {a : F P}
    (hp : RA.pcore a = some a) :
    RA.pcore (InG.inj (M := M) a) = some (InG.inj (M := M) a) := by
  rw [InG.pcore_inj, hp]; rfl

end InGLemmas

/-! # ownV: generic ownership of potentially higher-order resources -/

section OwnV
variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

theorem Coherent.single (a : Loc) {cell : ∀ n, M (RawPredAt M n)}
    (hcoh : Coherent cell) :
    Coherent (M := GHeap M) (fun n => (RAMap.single a (cell n) : GHeap M (RawPredAt M n))) :=
  fun n => by rw [RAMap.single_map, hcoh n]

/-- `Own` at singleton `GHeap`s.
This is needed for invariants and is specialised to `own` for first-order. -/
def ownCell (a : Loc) (cell : ∀ n, M (RawPredAt M n)) (hcoh : Coherent cell) : HPred M :=
  Own (M := GHeap M) (fun n => RAMap.single a (cell n)) (hcoh.single a)

variable {a : Loc} {cell : ∀ n, M (RawPredAt M n)} {hcoh : Coherent cell} {k : Knot M}

theorem ownCell_iff :
    ownCell a cell hcoh k ↔
      ∃ c, Finmap.lookup a k.resource = some c ∧ RA.inclEq (cell k.level) c :=
  RAMap.single_incl_iff

theorem ownCell_singleton {n : ℕ}
    (hv : RA.valid (RAMap.single a (cell n) : GHeap M (RawPredAt M n))) :
    (ownCell a cell hcoh) (Knot.mk' (RAMap.single a (cell n)) hv) :=
  ownCell_iff.mpr ⟨cell n, (RAMap.single_same _ _), OptionRA.incl_refl _⟩

/-- Ownership of a self-core coherent cell family is **persistent**. -/
theorem persistent_ownCell (hself : ∀ n, RA.pcore (cell n) = some (cell n)) :
    Persistent (ownCell a cell hcoh) :=
  persistent_Own (fun n => RAMap.core_single (hself n))

theorem ownCell_alloc (F : Finset Loc) {cell : ∀ n, M (RawPredAt M n)} (hcoh : Coherent cell)
    (hv : ∀ n, RA.valid (cell n)) :
    (emp : HPred M) ⊢ |==> (∃ₛ γ, ⌜γ ∉ F⌝ ∗ ownCell γ cell hcoh) := by
  intro k _
  apply bupd.intro
  intro k' _ xf hvalid
  have hvf : RA.valid xf := RA.valid_op_right _ _ hvalid
  obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset (xf.keys ∪ F)
  rw [Finset.mem_union, not_or] at hγ
  have hγf : Finmap.lookup γ xf = none :=
    Finmap.lookup_eq_none.mpr (fun hm => hγ.1 (Finmap.mem_keys.mpr hm))
  refine ⟨RAMap.single γ (cell k'.level), ?_, ?_⟩
  · rw [← RAMap.insert_eq_op_single hγf]
    exact RAMap.valid_insert hvf (hv _)
  · exact ⟨γ, sepConj_pure_intro_l hγ.2 entails_refl _ (ownCell_singleton _)⟩

end OwnV


/-! # own: ownership of first-order resources -/

section Own

-- M is the ambient resource. A is one specific first-order RA in it.
variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M] {A : Type} [RA A] [InG M (ConstRA A)]

/-! ### "Constant" cells (in the sense of being constant RA functors) -/

/-- Constant cells which have `g` at every level. -/
def constCellOf (g : A) : ∀ n, M (RawPredAt M n) :=
  fun n => InG.inj (F := ConstRA A) (P := RawPredAt M n) g

theorem constCellOf_coherent (g : A) :
    Coherent (constCellOf (M := M) (A := A) g) :=
  fun _ => InG.map_inj (F := ConstRA A) _ g

theorem constCellOf_op (g1 g2 : A) (n : ℕ) :
    constCellOf (M := M) g1 n ⬝ constCellOf (M := M) g2 n
      = constCellOf (M := M) (g1 ⬝ g2) n :=
  (InG.inj_op (F := ConstRA A) g1 g2).symm

theorem constCellOf_valid {g : A} {n : ℕ} :
    RA.valid (constCellOf (M := M) g n) ↔ RA.valid g :=
  InG.valid_inj (F := ConstRA A) g

theorem constCellOf_frame_closed {n : ℕ} (g : A) (c : M (RawPredAt M n))
    (h : RA.valid (constCellOf (M := M) g n ⬝ c)) :
    ∃ b : A, c = constCellOf (M := M) b n :=
  InG.inj_frame_closed (F := ConstRA A) g c h

theorem constCellOf_update {n : ℕ} {g : A} {B : A → Prop}
    (hupd : g ~~> B) :
    constCellOf (M := M) g n ~~> (fun c => ∃ b, B b ∧ c = constCellOf (M := M) b n) := by
  intro fr hfr
  cases fr with
  | none =>
    obtain ⟨b, hBb, hvb⟩ := hupd none (constCellOf_valid.mp hfr)
    exact ⟨_, ⟨b, hBb, rfl⟩, constCellOf_valid.mpr hvb⟩
  | some x =>
    obtain ⟨y, rfl⟩ := constCellOf_frame_closed g x hfr
    have hgy : RA.valid (g ⬝ y) :=
      (constCellOf_valid (M := M)).mp (by rw [← constCellOf_op]; exact hfr)
    obtain ⟨b, hBb, hvb⟩ := hupd (some y) hgy
    refine ⟨_, ⟨b, hBb, rfl⟩, ?_⟩
    show RA.valid (constCellOf (M := M) b n ⬝ constCellOf (M := M) y n)
    rw [constCellOf_op]
    exact constCellOf_valid.mpr hvb

theorem constCellOf_inclEq_map_iff {n : ℕ} {g : A} {c : M (RawPredAt M (n + 1))}
    (hvc : RA.valid c) :
    RA.inclEq (constCellOf g (n + 1)) c ↔
      RA.inclEq (constCellOf g n) (RAFunctor.map (·.1) c) := by
  constructor
  · intro hi
    rcases RA.inclEq_iff.mp hi with rfl | ⟨d, rfl⟩
    · exact RA.inclEq_iff.mpr (Or.inl (constCellOf_coherent g n))
    · rw [RAFunctor.map_op, constCellOf_coherent]
      exact RA.inclEq_iff.mpr (Or.inr ⟨_, rfl⟩)
  intro hi
  have hrefl : ∀ (a : A), (RAFunctor.map (fun p : RawPredAt M (n + 1) => p.1) c
      = constCellOf a n) → c = constCellOf a (n + 1) := by
    intro a hc
    obtain ⟨x1, hx1⟩ : ∃ x1 : A, c = constCellOf x1 (n + 1) :=
      InG.map_reflect (F := ConstRA A) _ c a hc
    rw [hx1, constCellOf_coherent x1 n] at hc
    exact hx1.trans (congrArg (fun y => constCellOf y (n + 1))
      (InG.inj_injective (F := ConstRA A) x1 a hc))
  rcases RA.inclEq_iff.mp hi with heq | ⟨d1, hd1⟩
  · exact RA.inclEq_iff.mpr (Or.inl (hrefl g heq))
  · have hvm : RA.valid (RAFunctor.map (fun p : RawPredAt M (n + 1) => p.1) c) :=
      RAFunctor.map_valid _ c hvc
    rw [hd1] at hvm
    obtain ⟨y, rfl⟩ := constCellOf_frame_closed g d1 hvm
    rw [constCellOf_op] at hd1
    refine RA.inclEq_iff.mpr (Or.inr ⟨constCellOf y (n + 1), ?_⟩)
    rw [constCellOf_op]
    exact hrefl (g ⬝ y) hd1

def own (γ : Loc) (g : A) : HPred M :=
  ownCell γ (constCellOf g) (constCellOf_coherent g)

theorem own_singleton {γ : Loc} {g : A} {n : ℕ}
    (hv : RA.valid (RAMap.single γ (constCellOf (M := M) g n) : GHeap M (RawPredAt M n))) :
    (own (M := M) γ g) (Knot.mk' (RAMap.single γ (constCellOf (M := M) g n)) hv) :=
  ownCell_singleton hv

theorem own_op {γ : Loc} {g1 g2 : A} :
    own (M := M) γ (g1 ⬝ g2) = (own γ g1 ∗ own γ g2) := by
  unfold own ownCell
  apply (Own_congr ?_).trans Own_op
  funext n
  rw [RAMap.single_op, constCellOf_op]

theorem own_bupd {γ : Loc} {g : A} {B : A → Prop}
    (hupd : g ~~> B) :
    own (M := M) γ g ⊢ |==> (∃ₛ g', ⌜B g'⌝ ∗ own γ g') := by
  have hstep := Own_bupd (M := GHeap M)
    (a := fun n => (RAMap.single γ (constCellOf (M := M) g n) : GHeap M (RawPredAt M n)))
    (ha := (constCellOf_coherent g).single γ)
    (X := {b : A // B b})
    (f := fun x n => (RAMap.single γ (constCellOf x.1 n) : GHeap M (RawPredAt M n)))
    (fun x => (constCellOf_coherent x.1).single γ)
    (fun n c hv => by
      obtain ⟨_, ⟨_, ⟨b, hB, rfl⟩, rfl⟩, hvm⟩ := RAMap.single_update (constCellOf_update hupd) c hv
      exact ⟨_, ⟨⟨b, hB⟩, rfl⟩, hvm⟩)
  refine entails_trans hstep (bupd_mono ?_)
  rintro k ⟨x, hx⟩
  exact ⟨x.1, sepConj_pure_intro_l x.2 entails_refl k hx⟩

theorem own_bupd_eq {γ : Loc} {g g' : A}
    (hupd : g ~~> (· = g')) :
    own (M := M) γ g ⊢ |==> (own γ g') := by
  refine (own_bupd hupd).trans (bupd_mono ?_)
  refine HPred.ex_elim (fun g2 => sepConj_pure_elim_l (fun hg2 => ?_))
  subst hg2
  exact entails_refl

theorem own_alloc {g : A} (hg : RA.valid g) :
    (emp : HPred M) ⊢ |==> (∃ₛ γ, own γ g) :=
  (ownCell_alloc ∅ (constCellOf_coherent g) (fun _ => constCellOf_valid.mpr hg)).trans
    (bupd_mono (HPred.ex_elim fun γ =>
      sep_weaken_l.trans (HPred.ex_intro (f := fun γ => own (M := M) γ g) γ)))

theorem own_valid {γ : Loc} {g : A} :
    own (M := M) γ g ⊢ ⌜RA.valid g⌝ := by
  apply entails_trans (Own_valid (M := GHeap M)
    (ha := (constCellOf_coherent (M := M) g).single γ))
  apply valid_elim
  intro n hv
  exact constCellOf_valid.mp (RAMap.valid_lookup hv (RAMap.single_same _ _))

instance timeless_own {γ : Loc} {g : A} : Timeless (own (M := M) γ g) := by
  constructor
  intro k hk
  by_cases hz : k.level = 0
  · exact Or.inl (later_false_iff.mpr hz)
  · refine Or.inr ?_
    obtain ⟨⟨n, φ⟩, hv⟩ := k
    cases n with
    | zero => exact absurd rfl hz
    | succ m =>
      obtain ⟨c', hc', hincl⟩ :=
        ownCell_iff.mp (hk _ (Plus.single (age_succ φ hv)))
      have hc2 : (Finmap.lookup γ φ).map (RAFunctor.map (M := M) (·.1)) = some c' :=
        (RAMap.lookup_map γ φ (·.1)).symm.trans hc'
      cases hlk : Finmap.lookup γ φ with
      | none => rw [hlk] at hc2; exact absurd hc2 (by simp)
      | some c =>
        rw [hlk, Option.map_some] at hc2
        obtain rfl : c' = RAFunctor.map (M := M) (·.1) c := (Option.some.inj hc2).symm
        exact ownCell_iff.mpr ⟨c, hlk, (constCellOf_inclEq_map_iff (RAMap.valid_lookup hv hlk)).mpr hincl⟩

theorem own_op_valid {γ : Loc} {g1 g2 : A} :
    (own (M := M) γ g1 ∗ own γ g2) ⊢ ⌜RA.valid (g1 ⬝ g2)⌝ ∗ own γ (g1 ⬝ g2) := by
  rw [← own_op]
  intro k hk
  exact sepConj_pure_intro_l (own_valid k hk) entails_refl k hk

theorem own_op_invalid {γ : Loc} {g1 g2 : A}
    (hbad : ¬ RA.valid (g1 ⬝ g2)) :
    (own (M := M) γ g1 ∗ own γ g2) ⊢ |==> (Falseₕ : HPred M) := by
  apply entails_trans own_op_valid
  apply sepConj_pure_elim_l
  intro hval
  exact absurd hval hbad

/-- Two resources that never compose must be at different cells. A consequence of the Datatypes à la carte sum model. -/
theorem own_ne {A1 A2 : Type} [RA A1] [RA A2] [InG M (ConstRA A1)] [InG M (ConstRA A2)]
    {γ1 γ2 : Loc} {g1 : A1} {g2 : A2}
    (hdisj : ∀ (P : Type) (a : A1) (b : A2),
      ¬ RA.valid (InG.inj (M := M) (F := ConstRA A1) (P := P) a
        ⬝ InG.inj (M := M) (F := ConstRA A2) (P := P) b)) :
    (own (M := M) γ1 g1 ∗ own (M := M) γ2 g2) ⊢ ⌜γ1 ≠ γ2⌝ := by
  rintro k ⟨_, _, ⟨h1, h2, hj, rfl, rfl⟩, hk1, hk2⟩
  obtain ⟨cell1, hc1, hin1⟩ := ownCell_iff.mp hk1
  obtain ⟨cell2, hc2, hin2⟩ := ownCell_iff.mp hk2
  simp only [Knot.mk'_resource, Knot.mk'_level] at hc1 hc2 hin1 hin2
  rintro rfl
  have hjc : Finmap.lookup γ1 k.resource = some (cell1 ⬝ cell2) := by
    rw [hj, RAMap.op_apply, hc1, hc2]; rfl
  have hv : RA.valid (cell1 ⬝ cell2) := RAMap.valid_lookup k.property hjc
  exact hdisj _ g1 g2 (RA.valid_of_incl (α := Option _) (RA.incl_op hin1 hin2) hv)

theorem persistent_own {γ : Loc} {g : A}
    (hg : RA.pcore g = some g) :
    Persistent (own (M := M) γ g) :=
  persistent_ownCell (fun _ => InG.pcore_inj_eq_self hg)

end Own

end Indirection

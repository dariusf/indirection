module

public import Mathlib.Data.Finmap
import Mathlib.Data.Fintype.EquivFin
public import Indirection.ProgramLogic.RA.Option
public import Indirection.ProgramLogic.RA.LocalUpdate

@[expose] public section

namespace Indirection

universe u

variable {K : Type} [DecidableEq K]

/-! ## Finite map RA -/

abbrev RAMap (K : Type) (α : Type u) [RA α] := Finmap (fun _ : K => α)

instance instZeroRAMap {α : Type u} [RA α] : Zero (RAMap K α) := ⟨∅⟩

namespace RAMap
variable {α : Type u} [RA α]

omit [DecidableEq K] in
@[simp] theorem zero_eq_empty : (0 : RAMap K α) = (∅ : RAMap K α) := rfl

/-- Given a list of keys and the values per key as a function, builds a map -/
def ofKeys (g : K → Option α) (ls : List K) : RAMap K α :=
  ls.foldr
    (fun l acc => match g l with | none => acc | some v => Finmap.insert l v acc)
    (∅ : RAMap K α)

theorem lookup_ofKeys (g : K → Option α) (l : K) :
    ∀ ls : List K,
      Finmap.lookup l (ofKeys g ls) = if l ∈ ls then g l else none := by
  intro ls
  unfold ofKeys
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.mem_cons]
    by_cases hx : l = x
    · subst hx
      cases hg : g l with
      | none => simp only [hg, ih]; by_cases hxs : l ∈ xs <;> simp [hxs]
      | some v => simp [Finmap.lookup_insert]
    · cases hg : g x with
      | none => simp only [ih]; simp [hx]
      | some v =>
        rw [Finmap.lookup_insert_of_ne _ hx, ih]; simp [hx]

omit [RA α] in
/-- Lookups of permutation-equivalent association lists agree -/
theorem alist_lookup_perm {a b : AList (fun _ : K => α)}
    (h : a.entries.Perm b.entries) (l : K) :
    a.lookup l = b.lookup l := by
  have he : (AList.toFinmap a : Finmap (fun _ : K => α)) = AList.toFinmap b := by
    apply Finmap.ext; simp only [AList.toFinmap_entries]; exact Quotient.sound h
  rw [← Finmap.lookup_toFinmap l a, ← Finmap.lookup_toFinmap l b, he]

omit [RA α] in
theorem alist_lookup_notMem {a : AList (fun _ : K => α)} {l : K}
    (h : l ∉ a.keys) : a.lookup l = none :=
  AList.lookup_eq_none.mpr (fun hm => h (AList.mem_keys.mpr hm))

/-- Pointwise combination of two maps -/
def op (m1 m2 : RAMap K α) : RAMap K α :=
  Finmap.liftOn₂ m1 m2
    (fun a1 a2 =>
      ofKeys (fun l => OptionRA.op (a1.lookup l) (a2.lookup l)) (a1.keys ++ a2.keys))
    (by
      intro a1 b1 a2 b2 h1 h2
      apply Finmap.ext_lookup; intro l
      have collapse : ∀ (x y : AList (fun _ : K => α)),
          Finmap.lookup l
              (ofKeys (fun l => OptionRA.op (x.lookup l) (y.lookup l)) (x.keys ++ y.keys))
            = OptionRA.op (x.lookup l) (y.lookup l) := by
        intro x y
        rw [lookup_ofKeys]
        by_cases hm : l ∈ x.keys ++ y.keys
        · rw [ite_eq_left hm]
        · rw [ite_eq_right hm]; rw [List.mem_append, not_or] at hm
          rw [alist_lookup_notMem hm.1, alist_lookup_notMem hm.2]; rfl
      rw [collapse a1 b1, collapse a2 b2,
        alist_lookup_perm h1 l, alist_lookup_perm h2 l])

def valid (m : RAMap K α) : Prop := ∀ l, RA.valid (m.lookup l)

def core (m : RAMap K α) : RAMap K α :=
  Finmap.liftOn m
    (fun a => ofKeys (fun l => Option.bind (a.lookup l) RA.pcore) a.keys)
    (by
      intro a b h
      apply Finmap.ext_lookup; intro l
      have collapse : ∀ (x : AList (fun _ : K => α)),
          Finmap.lookup l (ofKeys (fun l => Option.bind (x.lookup l) RA.pcore) x.keys)
            = Option.bind (x.lookup l) RA.pcore := by
        intro x
        rw [lookup_ofKeys]
        by_cases hm : l ∈ x.keys
        · rw [ite_eq_left hm]
        · rw [ite_eq_right hm, alist_lookup_notMem hm]; rfl
      rw [collapse a, collapse b, alist_lookup_perm h l])

def single (l : K) (a : α) : RAMap K α := Finmap.singleton l a

theorem lookup_op (m1 m2 : RAMap K α) (l : K) :
    Finmap.lookup l (op m1 m2) = OptionRA.op (m1.lookup l) (m2.lookup l) := by
  induction m1, m2 using Finmap.induction_on₂ with
  | H a1 a2 =>
    simp only [op, Finmap.liftOn₂_toFinmap]
    rw [lookup_ofKeys, Finmap.lookup_toFinmap, Finmap.lookup_toFinmap]
    by_cases hm : l ∈ a1.keys ++ a2.keys
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]; rw [List.mem_append, not_or] at hm
      rw [alist_lookup_notMem hm.1, alist_lookup_notMem hm.2]; rfl

theorem core_apply (m : RAMap K α) (l : K) :
    (core m).lookup l = Option.bind (m.lookup l) RA.pcore := by
  induction m using Finmap.induction_on with
  | H a =>
    simp only [core, Finmap.liftOn_toFinmap]
    rw [lookup_ofKeys, Finmap.lookup_toFinmap]
    by_cases hm : l ∈ a.keys
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm, alist_lookup_notMem hm]; rfl

theorem cellCore_op (x : Option α) : (Option.bind x RA.pcore) ⬝ x = x :=
  RA.pcore_op x _ (OptionRA.pcore_eq x)

theorem cellCore_idem (x : Option α) :
    Option.bind (Option.bind x RA.pcore) RA.pcore = Option.bind x RA.pcore :=
  Option.some.inj ((OptionRA.pcore_eq _).symm.trans
    (RA.pcore_idem x _ (OptionRA.pcore_eq x)))

theorem cellCore_mono (x y : Option α) :
    (Option.bind x RA.pcore) ⬝ (Option.bind (x ⬝ y) RA.pcore)
      = Option.bind (x ⬝ y) RA.pcore := by
  obtain ⟨cb, hcb, habs⟩ := RA.pcore_mono x y _ (OptionRA.pcore_eq x)
  obtain rfl : Option.bind (x ⬝ y) RA.pcore = cb :=
    Option.some.inj ((OptionRA.pcore_eq _).symm.trans hcb)
  exact habs

theorem cell_valid_iff (a : α) (y : Option α) :
    RA.valid ((some a) ⬝ y) ↔ RA.valid (RA.opM a y) := by
  cases y <;> exact Iff.rfl

end RAMap

instance instRAMapURA {α : Type u} [RA α] : URA (RAMap K α) where
  op := RAMap.op
  valid := RAMap.valid
  pcore m := some (RAMap.core m)
  op_comm a b := by
    apply Finmap.ext_lookup; intro l
    simp only [RAMap.lookup_op]; exact RA.op_comm _ _
  op_assoc a b c := by
    apply Finmap.ext_lookup; intro l
    simp only [RAMap.lookup_op]; exact RA.op_assoc _ _ _
  valid_op_left a b h := by
    intro l
    have hl := h l
    simp only [RAMap.lookup_op] at hl
    exact RA.valid_op_left _ _ hl
  pcore_op a c hc := by
    obtain rfl : c = RAMap.core a := (Option.some.inj hc).symm
    apply Finmap.ext_lookup; intro l
    simp only [RAMap.lookup_op, RAMap.core_apply]
    exact RAMap.cellCore_op (a.lookup l)
  pcore_idem a c hc := by
    obtain rfl : c = RAMap.core a := (Option.some.inj hc).symm
    show some (RAMap.core (RAMap.core a)) = some (RAMap.core a)
    congr 1
    apply Finmap.ext_lookup; intro l
    simp only [RAMap.core_apply]
    exact RAMap.cellCore_idem (a.lookup l)
  pcore_mono a c ca hc := by
    obtain rfl : ca = RAMap.core a := (Option.some.inj hc).symm
    refine ⟨RAMap.core (RAMap.op a c), rfl, ?_⟩
    apply Finmap.ext_lookup; intro l
    simp only [RAMap.lookup_op, RAMap.core_apply]
    exact RAMap.cellCore_mono (a.lookup l) (c.lookup l)
  unit := 0
  unit_op_left a := by
    apply Finmap.ext_lookup; intro l
    rw [RAMap.lookup_op, RAMap.zero_eq_empty, Finmap.lookup_empty]; rfl
  unit_valid l := by rw [RAMap.zero_eq_empty, Finmap.lookup_empty]; trivial
  unit_pcore := by
    refine congrArg some (Finmap.ext_lookup fun l => ?_)
    rw [RAMap.core_apply, RAMap.zero_eq_empty, Finmap.lookup_empty]; rfl

namespace RAMap
variable {α : Type u} [RA α]

@[simp] theorem zero_apply (l : K) : (0 : RAMap K α).lookup l = none := by
  rw [zero_eq_empty]; exact Finmap.lookup_empty l

theorem op_apply (m1 m2 : RAMap K α) (l : K) :
    (m1 ⬝ m2).lookup l = (m1.lookup l) ⬝ (m2.lookup l) := lookup_op m1 m2 l

theorem single_same (l : K) (a : α) : (single l a).lookup l = some a :=
  Finmap.lookup_singleton_eq

theorem single_ne {l l' : K} (a : α) (h : l' ≠ l) : (single l a).lookup l' = none := by
  rw [single, Finmap.lookup_eq_none]; simp [Finmap.mem_singleton, h]

theorem zero_op (f : RAMap K α) : (0 : RAMap K α) ⬝ f = f := by
  apply Finmap.ext_lookup; intro l
  rw [op_apply, zero_apply]; rfl

/-- Every finite heap has a location it does not occupy -/
theorem exists_fresh [Infinite K] (m : RAMap K α) :
    ∃ l, m.lookup l = none := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset m.keys
  exact ⟨l, Finmap.lookup_eq_none.mpr (fun h => hl (Finmap.mem_keys.mpr h))⟩

theorem valid_insert {m : RAMap K α} {l : K} {a : α}
    (hm : RA.valid m)
    (ha : RA.valid a) :
    RA.valid (m.insert l a) := by
  intro l1
  by_cases hl : l1 = l
  · subst hl
    rw [Finmap.lookup_insert]
    exact ha
  · rw [Finmap.lookup_insert_of_ne _ hl]
    exact hm l1

theorem op_apply_eq_none {a b : RAMap K α} {l : K}
    (h : (a ⬝ b).lookup l = none) : a.lookup l = none ∧ b.lookup l = none := by
  rw [op_apply] at h
  exact OptionRA.op_eq_none.mp h

theorem lookup_opM (m : RAMap K α) (f : Option (RAMap K α)) (l : K) :
    (RA.opM m f).lookup l = m.lookup l ⬝ f.elim none (fun m' => m'.lookup l) := by
  cases f <;> simp only [RA.opM, Option.elim, OptionRA.op_none_right, op_apply]

/-- A cell update lifts to the heap -/
theorem single_update {l : K} {a : α} {B : α → Prop}
    (hupd : a ~~> B) :
    single l a ~~> (fun m => ∃ b, B b ∧ m = single l b) := by
  intro f hv
  obtain ⟨b, hB, hvb⟩ := hupd _ ((cell_valid_iff a _).mp (by
    have := hv l; rwa [lookup_opM, single_same] at this))
  refine ⟨single l b, ⟨b, hB, rfl⟩, fun l' => ?_⟩
  rw [lookup_opM]
  by_cases hl : l' = l
  · subst hl; rw [single_same]; exact (cell_valid_iff b _).mpr hvb
  · rw [single_ne _ hl, OptionRA.op_none_left]
    have := hv l'
    rwa [lookup_opM, single_ne _ hl, OptionRA.op_none_left] at this

theorem op_zero (m : RAMap K α) : m ⬝ (0 : RAMap K α) = m := by
  apply Finmap.ext_lookup; intro l
  rw [op_apply, zero_apply, OptionRA.op_none_right]

/-- Build a map from the keys of another map -/
def ofKeysOf (g : K → Option α) (m : RAMap K α) : RAMap K α :=
  Finmap.liftOn m (fun a => ofKeys g a.keys) (by
    intro a b hp
    apply Finmap.ext_lookup; intro l
    rw [lookup_ofKeys, lookup_ofKeys]
    have hk : l ∈ a.keys ↔ l ∈ b.keys := (hp.map Sigma.fst).mem_iff
    by_cases hm : l ∈ a.keys
    · rw [ite_eq_left hm, ite_eq_left (hk.mp hm)]
    · rw [ite_eq_right hm, ite_eq_right (fun hb => hm (hk.mpr hb))])

theorem lookup_ofKeysOf (g : K → Option α) (m : RAMap K α) (l : K)
    (hs : ∀ l, g l ≠ none → Finmap.lookup l m ≠ none) :
    Finmap.lookup l (ofKeysOf g m) = g l := by
  revert hs
  induction m using Finmap.induction_on with
  | H a =>
    intro hs
    show Finmap.lookup l (ofKeys g a.keys) = _
    rw [lookup_ofKeys]
    by_cases hm : l ∈ a.keys
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      have hln : Finmap.lookup l (AList.toFinmap a) = none := by
        rw [Finmap.lookup_toFinmap]; exact alist_lookup_notMem hm
      by_contra hc
      exact hs l (fun he => hc he.symm) hln

theorem localUpdate_insert (σ : RAMap K α) (l : K) {y x' y' : α}
    (h : ∀ x, LocalUpdate x y x' y') :
    LocalUpdate σ (single l y) (σ.insert l x') (single l y') := by
  intro mz hvσ hd
  have hσ : ∀ l', σ.lookup l' = (RA.opM (single l y) mz).lookup l' :=
    fun l' => congrArg (Finmap.lookup l') hd
  cases mz with
  | none =>
    simp only [RA.opM] at hσ
    have hvy : RA.valid y := by
      have hv := hvσ l
      rw [hσ l, single_same] at hv
      exact hv
    obtain ⟨hvx', hx'⟩ := h y none hvy rfl
    constructor
    · exact valid_insert hvσ hvx'
    · apply Finmap.ext_lookup
      intro l'
      simp only [RA.opM]
      by_cases hle : l' = l
      · subst hle
        rw [Finmap.lookup_insert, single_same, hx']
        rfl
      · rw [Finmap.lookup_insert_of_ne _ hle, hσ l', single_ne _ hle, single_ne _ hle]
  | some g =>
    simp only [RA.opM] at hσ
    cases hg : g.lookup l with
    | none =>
      have hvy : RA.valid y := by
        have hv := hvσ l
        rw [hσ l, op_apply, single_same, hg, OptionRA.op_none_right] at hv
        exact hv
      obtain ⟨hvx', hx'⟩ := h y none hvy rfl
      constructor
      · exact valid_insert hvσ hvx'
      · apply Finmap.ext_lookup
        intro l'
        simp only [RA.opM]
        by_cases hle : l' = l
        · subst hle
          rw [Finmap.lookup_insert, op_apply, single_same, hg, OptionRA.op_none_right, hx']
          rfl
        · rw [Finmap.lookup_insert_of_ne _ hle, hσ l', op_apply, op_apply, single_ne _ hle, single_ne _ hle]
    | some d =>
      have hvy : RA.valid (y ⬝ d) := by
        have hv := hvσ l
        rw [hσ l, op_apply, single_same, hg, OptionRA.op_some_some] at hv
        exact hv
      obtain ⟨hvx', hx'⟩ := h (y ⬝ d) (some d) hvy rfl
      constructor
      · exact valid_insert hvσ hvx'
      · apply Finmap.ext_lookup
        intro l'
        simp only [RA.opM]
        by_cases hle : l' = l
        · subst hle
          rw [Finmap.lookup_insert, op_apply, single_same, hg, OptionRA.op_some_some, hx']
          rfl
        · rw [Finmap.lookup_insert_of_ne _ hle, hσ l', op_apply, op_apply, single_ne _ hle, single_ne _ hle]

theorem localUpdate_alloc (σ : RAMap K α) (l : K) (a : α)
    (hl : σ.lookup l = none)
    (hva : RA.valid a) :
    LocalUpdate σ 0 (σ.insert l a) (single l a) := by
  intro mz hvσ hd
  constructor
  · exact valid_insert hvσ hva
  · apply Finmap.ext_lookup
    intro l'
    have hσ : σ.lookup l' = (RA.opM (0 : RAMap K α) mz).lookup l' :=
      congrArg (Finmap.lookup l') hd
    by_cases hle : l' = l
    · subst hle
      rw [Finmap.lookup_insert]
      cases mz with
      | none =>
        simp only [RA.opM]
        rw [single_same]
      | some g =>
        simp only [RA.opM] at hσ ⊢
        rw [zero_op] at hσ
        rw [op_apply, single_same, ← hσ, hl, OptionRA.op_none_right]
    · rw [Finmap.lookup_insert_of_ne _ hle, hσ]
      cases mz with
      | none =>
        simp only [RA.opM]
        rw [zero_apply, single_ne _ hle]
      | some g =>
        simp only [RA.opM]
        rw [zero_op, op_apply, single_ne _ hle, OptionRA.op_none_left]

theorem valid_lookup {h : RAMap K α} (hv : RA.valid h) {l : K} {a : α}
    (hl : Finmap.lookup l h = some a) : RA.valid a := by
  have hvl := hv l; rw [hl] at hvl; exact hvl

theorem valid_of_lookup {h : RAMap K α}
    (hc : ∀ l a, Finmap.lookup l h = some a → RA.valid a) : RA.valid h := by
  intro l
  cases hl : Finmap.lookup l h with
  | none => trivial
  | some a => exact hc l a hl

theorem insert_eq_op_single {γ : K} {a : α} {h : RAMap K α}
    (hγ : Finmap.lookup γ h = none) :
    (Finmap.insert γ a h : RAMap K α) = single γ a ⬝ h := by
  apply Finmap.ext_lookup; intro l
  rw [op_apply]
  by_cases hl : l = γ
  · subst hl; rw [Finmap.lookup_insert, single_same, hγ]; rfl
  · rw [Finmap.lookup_insert_of_ne _ hl, single_ne _ hl]
    cases Finmap.lookup l h <;> rfl

theorem single_op (γ : K) (a b : α) :
    single γ a ⬝ single γ b = single γ (a ⬝ b) := by
  apply Finmap.ext_lookup; intro l
  rw [op_apply]
  by_cases hl : l = γ
  · subst hl; simp only [single_same]; rfl
  · simp only [single_ne _ hl]; rfl

theorem core_single {γ : K} {a : α} (h : RA.pcore a = some a) :
    URA.core (single γ a) = single γ a := by
  apply Finmap.ext_lookup; intro l
  apply Eq.trans (core_apply _ l)
  by_cases hl : l = γ
  · subst hl; simp only [single_same]; exact h
  · simp only [single_ne _ hl]; rfl

theorem single_incl_iff {γ : K} {c : α} {h : RAMap K α} :
    single γ c ≼ h ↔
      ∃ d, Finmap.lookup γ h = some d ∧ RA.inclEq c d := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [op_apply, single_same]
    cases hz : Finmap.lookup γ z with
    | none => exact ⟨c, rfl, OptionRA.incl_refl _⟩
    | some e => exact ⟨c ⬝ e, rfl, ⟨some e, rfl⟩⟩
  · rintro ⟨d, hd, hi⟩
    rcases RA.inclEq_iff.mp hi with rfl | ⟨e, rfl⟩
    · refine ⟨Finmap.erase γ h, Finmap.ext_lookup fun l => ?_⟩
      rw [op_apply]
      by_cases hl : l = γ
      · subst hl; rw [single_same, Finmap.lookup_erase, hd]; rfl
      · rw [single_ne _ hl, Finmap.lookup_erase_ne hl]
        cases Finmap.lookup l h <;> rfl
    · refine ⟨Finmap.insert γ e h, Finmap.ext_lookup fun l => ?_⟩
      rw [op_apply]
      by_cases hl : l = γ
      · subst hl; rw [single_same, Finmap.lookup_insert, hd]; rfl
      · rw [single_ne _ hl, Finmap.lookup_insert_of_ne _ hl]
        cases Finmap.lookup l h <;> rfl

end RAMap

abbrev RAMapF (K : Type) (M : Type → Type) [∀ P, RA (M P)] : Type → Type :=
  fun P => RAMap K (M P)

namespace RAMap

section Functor
variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

/-! ## Renaming predicates -/

def map {P Q : Type} (f : P → Q) (h : RAMap K (M P)) : RAMap K (M Q) :=
  { entries := h.entries.map (fun s => ⟨s.1, RAFunctor.map f s.2⟩)
    nodupKeys := by
      rw [← Multiset.nodup_keys]
      simp only [Multiset.keys, Multiset.map_map, Function.comp]
      exact Multiset.nodup_keys.mpr h.nodupKeys }

omit [DecidableEq K] in
@[simp]
theorem map_id {P : Type} (h : RAMap K (M P)) : h.map id = h := by
  apply Finmap.ext
  simp only [map, RAFunctor.map_id, id]
  simp

omit [DecidableEq K] in
@[simp]
theorem map_comp {P Q R : Type} (f : Q → R) (g : P → Q) (h : RAMap K (M P)) :
    h.map (f ∘ g) = (h.map g).map f := by
  apply Finmap.ext
  simp only [map, Multiset.map_map, Function.comp, RAFunctor.map_comp]

theorem lookup_map {P Q : Type} (l : K) (h : RAMap K (M P)) (f : P → Q) :
    Finmap.lookup l (h.map f) = (Finmap.lookup l h).map (RAFunctor.map f) := by
  induction h using Finmap.induction_on with
  | H as =>
    simp [Finmap.lookup, map, AList.lookup, Finmap.liftOn]
    induction as.entries with
    | nil => simp [List.dlookup]
    | cons x xs ih =>
      simp [List.dlookup]
      split_ifs with hcond
      · rfl
      · exact ih

theorem map_valid {P Q : Type} (f : P → Q) {h : RAMap K (M P)} (hv : RA.valid h) :
    RA.valid (h.map f) := by
  intro l
  rw [lookup_map]
  cases hl : Finmap.lookup l h with
  | none => trivial
  | some b => exact RAFunctor.map_valid f b (valid_lookup hv hl)

theorem core_map {P Q : Type} (f : P → Q) (h : RAMap K (M P)) :
    (core h).map f = core (h.map f) := by
  apply Finmap.ext_lookup; intro l
  rw [lookup_map, core_apply, core_apply, lookup_map]
  cases Finmap.lookup l h with
  | none => rfl
  | some c =>
    show (RA.pcore c).map (RAFunctor.map f) = RA.pcore (RAFunctor.map f c)
    rw [RAFunctor.map_pcore]

instance instRAMapFRAFunctor : RAFunctor (RAMapF K M) where
  map := RAMap.map
  map_id := by intro P; funext h; exact RAMap.map_id h
  map_comp f g := by funext h; exact RAMap.map_comp f g h
  map_op f a b := by
    apply Finmap.ext_lookup; intro l
    cases eA : Finmap.lookup l a <;> cases eB : Finmap.lookup l b <;>
      simp [lookup_map, op_apply, OptionRA.op_some_some, eA, eB, RAFunctor.map_op]
  map_pcore f a := by
    show some (core (a.map f)) = (some (core a)).map (RAMap.map f)
    rw [Option.map_some, core_map]
  map_valid f _ := RAMap.map_valid f
  map_split {P Q} f h x y hj hv := by
    classical
    have hex : ∀ l : K, ∃ p : Option (M P) × Option (M P),
        Finmap.lookup l h = p.1 ⬝ p.2 ∧
        p.1.map (RAFunctor.map f) = Finmap.lookup l x ∧
        p.2.map (RAFunctor.map f) = Finmap.lookup l y := by
      intro l
      have hjl : (Finmap.lookup l h).map (RAFunctor.map f)
          = Finmap.lookup l x ⬝ Finmap.lookup l y := by
        rw [← lookup_map, hj, op_apply]
      cases hh : Finmap.lookup l h with
      | none =>
        rw [hh] at hjl
        obtain ⟨hx, hy⟩ := OptionRA.op_eq_none.mp hjl.symm
        exact ⟨(none, none), rfl, hx.symm, hy.symm⟩
      | some m =>
        rw [hh] at hjl
        cases ex : Finmap.lookup l x with
        | none =>
          cases ey : Finmap.lookup l y with
          | none => rw [ex, ey] at hjl; simp at hjl
          | some ay =>
            rw [ex, ey] at hjl
            exact ⟨(none, some m), rfl, rfl, by simpa using hjl⟩
        | some ax =>
          cases ey : Finmap.lookup l y with
          | none =>
            rw [ex, ey] at hjl
            exact ⟨(some m, none), rfl, by simpa using hjl, rfl⟩
          | some ay =>
            rw [ex, ey] at hjl
            have hfm : RAFunctor.map f m = ax ⬝ ay := by simpa [OptionRA.op_some_some] using hjl
            have hvl : RA.valid (ax ⬝ ay) := by
              have hl := hv l
              rw [op_apply, ex, ey] at hl
              exact hl
            obtain ⟨x', y', rfl, hx', hy'⟩ := RAFunctor.map_split f m ax ay hfm hvl
            exact ⟨(some x', some y'), rfl, by simp [hx'], by simp [hy']⟩
    choose pk hpk1 hpk2 hpk3 using hex
    have hs : ∀ l, Finmap.lookup l h = none → (pk l).1 = none ∧ (pk l).2 = none :=
      fun l hl => OptionRA.op_eq_none.mp ((hpk1 l).symm.trans hl)
    have hl1 := fun l => RAMap.lookup_ofKeysOf (fun l => (pk l).1) h l
      (fun l hne hc => hne (hs l hc).1)
    have hl2 := fun l => RAMap.lookup_ofKeysOf (fun l => (pk l).2) h l
      (fun l hne hc => hne (hs l hc).2)
    refine ⟨RAMap.ofKeysOf (fun l => (pk l).1) h, RAMap.ofKeysOf (fun l => (pk l).2) h, ?_, ?_, ?_⟩
    · apply Finmap.ext_lookup; intro l
      rw [op_apply, hl1 l, hl2 l]
      exact hpk1 l
    · apply Finmap.ext_lookup; intro l
      rw [lookup_map, hl1 l]; exact hpk2 l
    · apply Finmap.ext_lookup; intro l
      rw [lookup_map, hl2 l]; exact hpk3 l

/-! ### One-cell heaps -/

theorem single_map {P Q : Type} (γ : K) (a : M P) (f : P → Q) :
    RAFunctor.map (M := RAMapF K M) f (single γ a) = single γ (RAFunctor.map f a) := by
  apply Finmap.ext_lookup; intro l
  apply Eq.trans (lookup_map l _ f)
  by_cases hl : l = γ
  · subst hl; simp only [single_same]; rfl
  · simp only [single_ne _ hl]; rfl

end Functor

end RAMap

end Indirection

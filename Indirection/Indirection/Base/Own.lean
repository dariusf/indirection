module

public import Indirection.Base.Separation

@[expose] public section

open scoped Classical

namespace Indirection

open Generic
open scoped Concrete

universe u v

/-! # Ownership -/

section Coherent
variable {W : Type → Type} [∀ P, URA (W P)] [RAFunctor W]
  {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

/-- A resource at every level (a family), well-formed in that aging correctly relates the levels.

To contrast this with Iris, there we own an element of the CMRA, and its approximations at each step index are implicit in its OFE structure. -/
def Coherent (a : ∀ n, M (RawPredAt W n)) : Prop :=
  ∀ n, RAFunctor.map (·.1) (a (n + 1)) = a n

/-- Coherence is closed under op -/
theorem Coherent.op {a b : ∀ n, M (RawPredAt W n)} (ha : Coherent a) (hb : Coherent b) :
    Coherent (fun n => a n ⬝ b n) :=
  fun n => by rw [RAFunctor.map_op, ha n, hb n]

end Coherent

section CoherentUnital
variable {W : Type → Type} [∀ P, URA (W P)] [RAFunctor W]
  {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

/-- A unit resource is coherent. -/
theorem Coherent.unit : Coherent (fun n => (URA.unit : M (RawPredAt W n))) :=
  fun _ => RAFunctor.map_unit _

/-- Coherence is closed under core -/
theorem Coherent.core {a : ∀ n, M (RawPredAt W n)} (ha : Coherent a) :
    Coherent (fun n => URA.core (a n)) :=
  fun n => by rw [← RAFunctor.core_map, ha n]

end CoherentUnital

section
variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

theorem Own_hereditary {a : ∀ n, M (RawPredAt M n)}
    (ha : Coherent a) :
    hereditary (fun k : Knot M => a k.level ≼ k.resource) := by
  apply hereditary_of_age_kext
  · intro k k' hage h
    obtain ⟨⟨n, x⟩, hv⟩ := k
    cases n with
    | zero => simp [age, age1] at hage
    | succ m =>
      simp only [age, age1] at hage
      cases hage
      have hmap := RAFunctor.incl_map (·.1) h
      rwa [ha m] at hmap
  · rintro ⟨⟨n, x⟩, hv⟩ ⟨kv', hv'⟩ ⟨z, hz⟩ h
    dsimp only [Knot.level, Knot.resource] at hz h
    cases hz
    exact RA.incl_trans h ⟨z, rfl⟩

/-- Ownership of (a coherent family of) resources -/
def Own (a : ∀ n, M (RawPredAt M n)) (ha : Coherent a) : HPred M :=
  ⟨fun k => a k.level ≼ k.resource, Own_hereditary ha⟩

theorem Own_congr {a b : ∀ n, M (RawPredAt M n)} {ha : Coherent a} {hb : Coherent b}
    (h : a = b) : Own a ha = Own b hb := by subst h; rfl

theorem Own_mono {a b : ∀ n, M (RawPredAt M n)} {ha : Coherent a} {hb : Coherent b}
    (h : ∀ n, a n ≼ b n) : Own b hb ⊢ Own a ha :=
  fun k hk => RA.incl_trans (h k.level) hk

theorem valid_hereditary {a : ∀ n, M (RawPredAt M n)}
    (ha : Coherent a) :
    hereditary (fun k : Knot M => RA.valid (a k.level)) := by
  apply hereditary_of_age_kext
  · intro k k1 hage h
    obtain ⟨⟨n, x⟩, hv⟩ := k
    cases n with
    | zero => simp [age, age1] at hage
    | succ m =>
      simp only [age, age1] at hage
      cases hage
      have hmap := RAFunctor.map_valid (·.1) _ h
      rwa [ha m] at hmap
  · intro k k1 hext h
    rwa [kext_level hext]

def Valid (a : ∀ n, M (RawPredAt M n)) (ha : Coherent a) : HPred M :=
  ⟨fun k => RA.valid (a k.level), valid_hereditary ha⟩

theorem Own_valid {a : ∀ n, M (RawPredAt M n)} {ha : Coherent a} :
    Own a ha ⊢ Valid a ha := by
  intro k h
  exact RA.valid_of_incl h k.property

theorem valid_elim {a : ∀ n, M (RawPredAt M n)} {ha : Coherent a} {φ : Prop}
    (hφ : ∀ n, RA.valid (a n) → φ) :
    Valid a ha ⊢ ⌜φ⌝ := by
  intro k h
  exact hφ _ h

theorem Own_split {a b : ∀ n, M (RawPredAt M n)} {ha : Coherent a} {hb : Coherent b} :
    Own _ (ha.op hb) ⊢ Own a ha ∗ Own b hb := by
  rintro ⟨⟨n, x⟩, hv⟩ ⟨c, hc⟩
  dsimp only [Knot.level, Knot.resource] at hc ⊢
  refine sepConj.intro (a n) (b n ⬝ c) ?_ (URA.incl_refl _) ⟨c, rfl⟩
  show x = a n ⬝ (b n ⬝ c)
  exact hc.trans (RA.op_assoc _ _ _)

theorem Own_combine {a b : ∀ n, M (RawPredAt M n)} {ha : Coherent a} {hb : Coherent b} :
    Own a ha ∗ Own b hb ⊢ Own _ (ha.op hb) := by
  rintro ⟨⟨n, x⟩, hv⟩ ⟨_, _, ⟨x₁, x₂, heq, rfl, rfl⟩, h₁, h₂⟩
  dsimp only [Knot.level, Knot.resource] at heq h₁ h₂
  show a n ⬝ b n ≼ x
  rw [heq]
  exact RA.incl_op h₁ h₂

theorem Own_op {a b : ∀ n, M (RawPredAt M n)} {ha : Coherent a} {hb : Coherent b} :
    Own _ (ha.op hb) = Own a ha ∗ Own b hb :=
  HPred.ext fun _ => ⟨fun h => Own_split _ h, fun h => Own_combine _ h⟩

theorem Own_dup {a : ∀ n, M (RawPredAt M n)} {ha : Coherent a}
    (hidem : ∀ n, a n ⬝ a n = a n) : Own a ha ⊢ Own a ha ∗ Own a ha := by
  rintro ⟨⟨n, x⟩, hv⟩ ⟨c, hc⟩
  dsimp only [Knot.level, Knot.resource] at hc ⊢
  refine sepConj.intro x (a n) ?_ ⟨c, hc⟩ (URA.incl_refl _)
  show x = x ⬝ a n
  exact ((RA.op_comm _ _).trans (RA.absorb_of_incl (hidem n) ⟨c, hc⟩)).symm

theorem Own_unit : (empSep : HPred M) ⊢ Own _ Coherent.unit :=
  fun k _ => URA.unit_incl k.resource

/-! ### Frame-preserving update -/

/-- If the owned resource can be frame-preservingly updated at every level (`hupd`), then owning it lets us update to owning one of the possible results.

The update may be nondeterministic. `X` is the set of outcomes. `f` maps each to a resource. -/
theorem Own_bupd {a : ∀ n, M (RawPredAt M n)} {ha : Coherent a} {X : Type}
    {f : X → ∀ n, M (RawPredAt M n)} (hf : ∀ x, Coherent (f x))
    (hupd : ∀ n, a n ~~> (fun y => ∃ x, y = f x n)) :
    Own a ha ⊢ |==> (∃ₕ x. Own (f x) (hf x)) := by
  intro k hk
  apply bupd.intro
  intro k' hnec xf hvalid
  obtain ⟨c, hc⟩ : a k'.level ≼ k'.resource := hpred_necR (Own a ha) hnec hk
  have hv : RA.valid (RA.opM (a k'.level) (some (c ⬝ xf))) := by
    show RA.valid (a k'.level ⬝ (c ⬝ xf))
    rw [← RA.op_assoc (a k'.level) c xf, ← hc]
    exact hvalid
  obtain ⟨y, ⟨x, rfl⟩, hvy⟩ := hupd k'.level (some (c ⬝ xf)) hv
  refine ⟨f x k'.level ⬝ c, ?_, x, c, rfl⟩
  rw [RA.op_assoc (f x k'.level) c xf]
  exact hvy

/-! ### Persistence -/

theorem Own_core {a : ∀ n, M (RawPredAt M n)} {ha : Coherent a} :
    Own a ha ⊢ □ Own _ ha.core := by
  intro k h
  show URA.core (a k.level) ≼ URA.core k.resource
  obtain ⟨cb, hcb, hincl⟩ := RA.pcore_mono_incl h (URA.core_spec (a k.level))
  rw [URA.core_spec k.resource] at hcb
  exact Option.some.inj hcb ▸ hincl

theorem persistent_Own {a : ∀ n, M (RawPredAt M n)} {ha : Coherent a}
    (hself : ∀ n, URA.core (a n) = a n) : Persistent (Own a ha) where
  intro := by
    intro k h
    have hc : URA.core (a k.level) ≼ URA.core k.resource :=
      Own_core (ha := ha) k h
    rw [hself k.level] at hc
    exact hc
  elim := persistently_elim

end

end Indirection

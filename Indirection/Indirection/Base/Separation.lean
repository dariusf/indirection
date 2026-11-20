module

public import Indirection.Base.Knot

@[expose] public section

namespace Indirection

open Generic

universe u v

section
variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

/-# Splitting and aging commute -/

/-- k1 and k2 join to form k, i.e. the lifting of op to knots.
All knots must be at the same level.
A separation algebra-style relation is used because it's partial. It's possible to make this Iris-style by moving the validity from Knot to entailment, but the tradeoffs here have yet to be evaluated. -/
def Knot.Join (k1 k2 k : Knot M) : Prop :=
  ∃ (a b : M (RawPredAt M k.level)) (heq : k.resource = a ⬝ b),
    k1 = Knot.mk' a (RA.valid_op_left_of_eq heq k.property) ∧
    k2 = Knot.mk' b (RA.valid_op_right_of_eq heq k.property)

theorem Knot.Join.of_eq {k : Knot M} {a b : M (RawPredAt M k.level)} (heq : k.resource = a ⬝ b) :
    Knot.Join (Knot.mk' a (RA.valid_op_left_of_eq heq k.property))
      (Knot.mk' b (RA.valid_op_right_of_eq heq k.property)) k :=
  ⟨a, b, heq, rfl, rfl⟩

theorem Knot.Join.symm {k1 k2 k : Knot M} (hj : Knot.Join k1 k2 k) : Knot.Join k2 k1 k := by
  obtain ⟨a, b, heq, rfl, rfl⟩ := hj
  exact Knot.Join.of_eq (heq.trans (RA.op_comm a b))

theorem Knot.Join.level_left {k1 k2 k : Knot M} (hj : Knot.Join k1 k2 k) : k1.level = k.level := by
  obtain ⟨a, b, heq, rfl, rfl⟩ := hj
  rfl

theorem Knot.Join.level_right {k1 k2 k : Knot M} (hj : Knot.Join k1 k2 k) : k2.level = k.level :=
  hj.symm.level_left

theorem Knot.Join.level_frame {k1 k2 kf kt1 kt2 : Knot M}
    (h1 : Knot.Join k1 kf kt1)
    (h2 : Knot.Join k2 kf kt2) :
    k2.level = k1.level :=
  h2.level_left.trans (h2.level_right.symm.trans (h1.level_right.trans h1.level_left.symm))

/-- A relation R commutes with splitting -/
def JoinCommut (R : Knot M → Knot M → Prop) : Prop :=
  ∀ {k1 k2 k k' : Knot M}, Knot.Join k1 k2 k → R k k' →
    ∃ k1' k2', Knot.Join k1' k2' k' ∧ R k1 k1' ∧ R k2 k2'

theorem JoinCommut.star {R : Knot M → Knot M → Prop}
    (h : JoinCommut R) :
    JoinCommut (Star R) := by
  intro k1 k2 k k' hj hs
  induction hs with
  | refl => exact ⟨k1, k2, hj, .refl, .refl⟩
  | tail _ hr ih =>
    obtain ⟨_, _, hj', s1, s2⟩ := ih
    obtain ⟨_, _, hj'', r1, r2⟩ := h hj' hr
    exact ⟨_, _, hj'', s1.tail r1, s2.tail r2⟩

theorem JoinCommut.plus {R : Knot M → Knot M → Prop}
    (h : JoinCommut R) :
    JoinCommut (Plus R) := by
  intro k1 k2 k k' hj hp
  induction hp with
  | single hr =>
    obtain ⟨_, _, hj', r1, r2⟩ := h hj hr
    exact ⟨_, _, hj', .single r1, .single r2⟩
  | tail _ hr ih =>
    obtain ⟨_, _, hj', p1, p2⟩ := ih
    obtain ⟨_, _, hj'', r1, r2⟩ := h hj' hr
    exact ⟨_, _, hj'', p1.tail r1, p2.tail r2⟩

theorem JoinCommut.comp {R S : Knot M → Knot M → Prop}
    (hR : JoinCommut R) (hS : JoinCommut S) :
    JoinCommut (fun k k' => ∃ m, R k m ∧ S m k') := by
  rintro k1 k2 k k' hj ⟨m, hr, hs⟩
  obtain ⟨_, _, hj', r1, r2⟩ := hR hj hr
  obtain ⟨_, _, hj'', s1, s2⟩ := hS hj' hs
  exact ⟨_, _, hj'', ⟨_, r1, s1⟩, ⟨_, r2, s2⟩⟩

theorem age_op :
    JoinCommut (age (M := M)) := by
  rintro k1 k2 k k' ⟨a, b, heq, rfl, rfl⟩ h_age
  obtain ⟨⟨n, x⟩, h_valid⟩ := k
  cases n with
  | zero => simp [age, age1] at h_age
  | succ m =>
    simp only [age, age1] at h_age
    cases h_age
    exact ⟨_, _,
      Knot.Join.of_eq ((congrArg (RAFunctor.map (·.1)) heq).trans (RAFunctor.map_op _ a b)),
      age_succ a _, age_succ b _⟩

theorem age_op_inv {k1' k2' k k' : Knot M}
    (hj : Knot.Join k1' k2' k')
    (h_age : age k k') :
    ∃ k1 k2, Knot.Join k1 k2 k ∧ age k1 k1' ∧ age k2 k2' := by
  obtain ⟨a, b, heq, rfl, rfl⟩ := hj
  obtain ⟨⟨n, x⟩, h_valid⟩ := k
  cases n with
  | zero => simp [age, age1] at h_age
  | succ m =>
    simp only [age, age1] at h_age
    cases h_age
    have hvab : RA.valid ((a ⬝ b)) := by
      rw [← heq]; exact RAFunctor.map_valid _ _ h_valid
    obtain ⟨a', b', heq', ha, hb⟩ :=
      RAFunctor.map_split (·.1) x a b heq hvab
    subst ha; subst hb
    exact ⟨_, _, Knot.Join.of_eq heq', age_succ a' _, age_succ b' _⟩

theorem necR_op : JoinCommut (necR (M := M)) :=
  age_op.star

theorem laterR_op : JoinCommut (laterR (M := M)) :=
  age_op.plus

theorem kext_op : JoinCommut (kext (M := M)) := by
  rintro k1 k2 ⟨⟨n, x⟩, hv⟩ ⟨kv', hv'⟩ ⟨x1, x2, heq, rfl, rfl⟩ ⟨z, hz⟩
  dsimp only [Knot.level, Knot.resource] at hz heq x1 x2 z
  cases hz
  have heq' : x ⬝ z = x1 ⬝ (x2 ⬝ z) := by
    rw [heq]
    exact RA.op_assoc x1 x2 z
  exact ⟨_, _, Knot.Join.of_eq (a := x1) (b := x2 ⬝ z) heq', kext_refl _,
    kext_of_op (z := z) rfl⟩

theorem necR_ext_op : JoinCommut (necR_ext (M := M)) :=
  necR_op.comp kext_op

/-# Separating conjunction -/

theorem sepConj_hereditary (P Q : HPred M) :
    hereditary (fun k : Knot M => ∃ k1 k2, Knot.Join k1 k2 k ∧ P k1 ∧ Q k2) := by
  intro k k' ⟨k1, k2, hj, hx1, hx2⟩ hext
  obtain ⟨_, _, hj', h1, h2⟩ := necR_ext_op hj hext
  exact ⟨_, _, hj', hpred_mono P h1 hx1, hpred_mono Q h2 hx2⟩

def sepConj (P Q : HPred M) : HPred M :=
  ⟨fun k => ∃ k1 k2, Knot.Join k1 k2 k ∧ P k1 ∧ Q k2, sepConj_hereditary P Q⟩

namespace Concrete
scoped infixr:61 " ∗ " => sepConj
end Concrete

open scoped Concrete

theorem sepConj.intro {P Q : HPred M} {k : Knot M} (a b : M (RawPredAt M k.level))
    (heq : k.resource = a ⬝ b)
    (hp : P (Knot.mk' a (RA.valid_op_left_of_eq heq k.property)))
    (hq : Q (Knot.mk' b (RA.valid_op_right_of_eq heq k.property))) :
    (P ∗ Q) k := by
  exact ⟨_, _, Knot.Join.of_eq heq, hp, hq⟩

theorem sepConj.elim {P Q : HPred M} {k : Knot M}
    (h : (P ∗ Q) k) :
    ∃ a b : M (RawPredAt M k.level), ∃ heq : k.resource = a ⬝ b,
      P (Knot.mk' a (RA.valid_op_left_of_eq heq k.property)) ∧
      Q (Knot.mk' b (RA.valid_op_right_of_eq heq k.property)) := by
  obtain ⟨_, _, ⟨a, b, heq, rfl, rfl⟩, hp, hq⟩ := h
  exact ⟨a, b, heq, hp, hq⟩

theorem sepConj_comm_mp {P Q : HPred M} : P ∗ Q ⊢ Q ∗ P :=
  fun _ ⟨k1, k2, hj, hx1, hx2⟩ => ⟨k2, k1, hj.symm, hx2, hx1⟩

theorem sepConj_comm {P Q : HPred M} : P ∗ Q = Q ∗ P :=
  entails_antisym sepConj_comm_mp sepConj_comm_mp

theorem sepConj_assoc_mp {P Q R : HPred M} : (P ∗ Q) ∗ R ⊢ P ∗ (Q ∗ R) := by
  intro k h
  obtain ⟨x1, x2, heq, h1, hx2⟩ := sepConj.elim h
  obtain ⟨x₃, x₄, heq', hx₃, hx₄⟩ := sepConj.elim h1
  dsimp at x₃ x₄ heq'
  refine sepConj.intro x₃ (x₄ ⬝ x2) ?_ hx₃ (sepConj.intro x₄ x2 rfl hx₄ hx2)
  rw [heq, heq']
  exact RA.op_assoc x₃ x₄ x2

theorem sepConj_assoc_mpr {P Q R : HPred M} : P ∗ (Q ∗ R) ⊢ (P ∗ Q) ∗ R := by
  intro k h
  obtain ⟨x1, x2, heq, hx1, h2⟩ := sepConj.elim h
  obtain ⟨x₃, x₄, heq', hx₃, hx₄⟩ := sepConj.elim h2
  dsimp at x₃ x₄ heq'
  refine sepConj.intro (x1 ⬝ x₃) x₄ ?_ (sepConj.intro x1 x₃ rfl hx1 hx₃) hx₄
  rw [heq, heq']
  exact (RA.op_assoc x1 x₃ x₄).symm

theorem sepConj_assoc {P Q R : HPred M} : (P ∗ Q) ∗ R = P ∗ (Q ∗ R) :=
  entails_antisym sepConj_assoc_mp sepConj_assoc_mpr

theorem sepConj_mono {P P' Q Q' : HPred M} (h1 : P ⊢ Q) (h2 : P' ⊢ Q') : P ∗ P' ⊢ Q ∗ Q' :=
  fun _ ⟨x1, x2, hx, hx1, hx2⟩ => ⟨x1, x2, hx, h1 _ hx1, h2 _ hx2⟩

theorem sepConj_mono_l {P P' Q : HPred M} (h : P ⊢ Q) : P ∗ P' ⊢ Q ∗ P' :=
  sepConj_mono h entails_refl

theorem sepConj_mono_r {P P' Q' : HPred M} (h : P' ⊢ Q') : P ∗ P' ⊢ P ∗ Q' :=
  sepConj_mono entails_refl h

/-! ### Separating conjunction and existential -/

theorem sepConj_ex_l {α : Sort u} {P : HPred M} {f : α → HPred M} : P ∗ (∃ₕ x. f x) = (∃ₕ x. P ∗ f x) :=
  HPred.ext fun _ =>
    ⟨fun ⟨x1, x2, heq, hx1, ⟨a, hx2⟩⟩ => ⟨a, x1, x2, heq, hx1, hx2⟩,
      fun ⟨a, x1, x2, heq, hx1, hx2⟩ => ⟨x1, x2, heq, hx1, ⟨a, hx2⟩⟩⟩

theorem sepConj_ex_r {α : Sort u} {f : α → HPred M} {P : HPred M} : (∃ₕ x. f x) ∗ P = (∃ₕ x. f x ∗ P) :=
  HPred.ext fun _ =>
    ⟨fun ⟨x1, x2, heq, ⟨a, hx1⟩, hx2⟩ => ⟨a, x1, x2, heq, hx1, hx2⟩,
      fun ⟨a, x1, x2, heq, hx1, hx2⟩ => ⟨x1, x2, heq, ⟨a, hx1⟩, hx2⟩⟩

theorem ex_sep_elim {α : Sort u} {f : α → HPred M} {P Q : HPred M}
    (h : ∀ x, f x ∗ P ⊢ Q) : (∃ₕ x. f x) ∗ P ⊢ Q := by
  rw [sepConj_ex_r]
  exact HPred.ex_elim h

/-! ### Separating conjunction and forall -/

theorem sepConj_all_l {α : Type} {P : HPred M} {f : α → HPred M} : P ∗ (∀ₕ x. f x) ⊢ ∀ₕ x. P ∗ f x :=
  fun _ ⟨x1, x2, heq, hx1, hx2⟩ a => ⟨x1, x2, heq, hx1, hx2 a⟩

/-! ### Separating conjunction and disjunction -/

/-- Case a disjunction sitting to the left of a resource. -/
theorem sepConj_or_l {P Q R : HPred M} : P ∗ (Q ∨ₕ R) = (P ∗ Q ∨ₕ P ∗ R) := by
  apply HPred.ext
  intro k
  constructor
  · rintro ⟨x1, x2, heq, hx1, hx2 | hx2⟩
    · exact .inl ⟨x1, x2, heq, hx1, hx2⟩
    · exact .inr ⟨x1, x2, heq, hx1, hx2⟩
  · rintro (⟨x1, x2, heq, hx1, hx2⟩ | ⟨x1, x2, heq, hx1, hx2⟩)
    · exact ⟨x1, x2, heq, hx1, .inl hx2⟩
    · exact ⟨x1, x2, heq, hx1, .inr hx2⟩

theorem sepConj_or_r {P Q R : HPred M} : (P ∨ₕ Q) ∗ R = (P ∗ R ∨ₕ Q ∗ R) := by
  rw [sepConj_comm, sepConj_or_l, sepConj_comm (P := R), sepConj_comm (P := R)]

/-- The logic is affine -/
def empSep : HPred M := Trueₕ

namespace Concrete
scoped notation:max "⌜" P "⌝" => prop P
end Concrete

/-- Consequence of affinity -/
theorem sep_weaken_r {P Q : HPred M} : P ∗ Q ⊢ P := by
  rintro ⟨⟨n, x⟩, hv⟩ ⟨_, _, ⟨x1, x2, heq, rfl, rfl⟩, hx1, hx2⟩
  dsimp only [Knot.level, Knot.resource] at x1 x2 heq
  exact hpred_kext P (kext_of_op (z := x2) (congrArg (fun y => (⟨n, y⟩ : RawKnot M)) heq)) hx1

/-- Consequence of affinity -/
theorem sep_weaken_l {P Q : HPred M} : P ∗ Q ⊢ Q :=
  sepConj_comm_mp.trans sep_weaken_r

theorem sepConj_emp_l_mpr {P : HPred M} : P ⊢ empSep ∗ P :=
  fun k hk => sepConj.intro _ k.resource (URA.unit_op_left k.resource).symm trivial hk

theorem sepConj_emp_r_mpr {P : HPred M} : P ⊢ P ∗ empSep :=
  fun k hk => sepConj.intro k.resource _ (URA.unit_op_right k.resource).symm hk trivial

theorem sepConj_emp_l {P : HPred M} : empSep ∗ P = P :=
  entails_antisym sep_weaken_l sepConj_emp_l_mpr

theorem sepConj_emp_r {P : HPred M} : P ∗ empSep = P :=
  entails_antisym sep_weaken_r sepConj_emp_r_mpr

theorem later_emp_timeless : ▷ (empSep : HPred M) ⊢ ◇ empSep :=
  fun _ _ => Or.inr trivial

/-! ### Separating conjunction and the pure assertion -/

theorem sepConj_pure_elim_l {φ : Prop} {P Q : HPred M} (h : φ → P ⊢ Q) : ⌜φ⌝ ∗ P ⊢ Q :=
  fun k hk => h (sep_weaken_r k hk) k (sep_weaken_l k hk)

theorem sepConj_pure_intro_l {φ : Prop} {P Q : HPred M} (hφ : φ) (h : P ⊢ Q) : P ⊢ ⌜φ⌝ ∗ Q :=
  fun k hk => sepConj.intro _ k.resource (URA.unit_op_left k.resource).symm hφ (h k hk)

theorem and_pure_sep_l {φ : Prop} {P R Q : HPred M} (h : φ → P ∗ R ⊢ Q) :
    (⌜φ⌝ ∧ₕ P) ∗ R ⊢ Q := by
  rintro k ⟨h1, h2, hj, ⟨hφ, hP⟩, hR⟩
  exact h hφ k ⟨h1, h2, hj, hP, hR⟩

theorem pure_elim {φ : Prop} {P Q : HPred M} (hφ : P ⊢ ⌜φ⌝) (h : φ → P ⊢ Q) : P ⊢ Q :=
  fun k hk => h (hφ k hk) k hk

/-! ### Separating conjunction and later -/

theorem later_sepConj_mp {P Q : HPred M} : ▷ (P ∗ Q) ⊢ (▷ P ∗ ▷ Q) := by
  intro k hk
  obtain ⟨⟨n, φ⟩, hv⟩ := k
  cases n with
  | zero =>
    refine sepConj.intro φ (URA.unit : M (RawPredAt M 0))
      (URA.unit_op_right φ).symm ?_ ?_ <;>
      exact fun k' hl => (Nat.not_lt_zero _ (laterR_level hl)).elim
  | succ m =>
    obtain ⟨_, _, hj, hP, hQ⟩ := hk _ (Plus.single (age_succ φ hv))
    obtain ⟨_, _, hj', ha, hb⟩ := age_op_inv hj (age_succ φ hv)
    exact ⟨_, _, hj',
      fun _ hl => hpred_necR P (necR_of_age_laterR ha hl) hP,
      fun _ hl => hpred_necR Q (necR_of_age_laterR hb hl) hQ⟩

theorem later_sepConj_mpr {P Q : HPred M} : ▷ P ∗ ▷ Q ⊢ ▷ (P ∗ Q) := by
  intro k ⟨k1, k2, hj, hx1, hx2⟩ k' h_later
  obtain ⟨_, _, hj', h_later1, h_later2⟩ := laterR_op hj h_later
  exact ⟨_, _, hj', hx1 _ h_later1, hx2 _ h_later2⟩

/-- `▷` distributes over `∗` -/
theorem later_sepConj {P Q : HPred M} : ▷ (P ∗ Q) = (▷ P ∗ ▷ Q) :=
  entails_antisym later_sepConj_mp later_sepConj_mpr

/-! ### Magic wand -/

theorem Knot.Join.kext_left {k1 k2 kx kc : Knot M} (hj : Knot.Join k2 kx kc) (hext : kext k1 k2) :
    ∃ kx', Knot.Join k1 kx' kc ∧ kext kx kx' := by
  obtain ⟨⟨m, r⟩, hv1⟩ := k1
  obtain ⟨z, hz⟩ := hext
  obtain ⟨⟨n, c⟩, hvc⟩ := kc
  obtain ⟨a, b, heq, rfl, rfl⟩ := hj
  dsimp only [Knot.level, Knot.resource, Knot.mk'] at hz a b heq
  cases hz
  have heq' : c = r ⬝ (b ⬝ z) := by
    rw [heq, RA.op_comm b z]; exact RA.op_assoc r z b
  exact ⟨_, Knot.Join.of_eq (k := ⟨⟨m, c⟩, hvc⟩) heq', kext_of_op rfl⟩

theorem wand_hereditary (P Q : HPred M) :
    hereditary (fun k : Knot M =>
      ∀ k', necR k k' → ∀ kx kc, Knot.Join k' kx kc → P kx → Q kc) := by
  intro k k1 hk ⟨m, h_nec, h_ext⟩ k2 h_nec2 kx kc hj hx
  obtain ⟨k3, h_nec3, h_ext3⟩ := kext_necR_commut h_ext h_nec2
  obtain ⟨kx', hj', hx_ext⟩ := hj.kext_left h_ext3
  exact hk k3 (Star.trans h_nec h_nec3) kx' kc hj' (hpred_kext P hx_ext hx)

def wand (P Q : HPred M) : HPred M :=
  ⟨fun k => ∀ k', necR k k' → ∀ kx kc, Knot.Join k' kx kc → P kx → Q kc, wand_hereditary P Q⟩

namespace Concrete
scoped infixr:60 " -∗ " => wand
end Concrete

theorem wand.intro {P Q : HPred M} {k : Knot M}
    (h : ∀ k', necR k k' → ∀ x (h_valid : RA.valid (k'.resource ⬝ x)),
      P (Knot.mk' x (RA.valid_op_right _ _ h_valid)) →
      Q (Knot.mk' (k'.resource ⬝ x) h_valid)) :
    (P -∗ Q) k := by
  intro k' h_nec kx kc hj hx
  obtain ⟨a, b, heq, rfl, rfl⟩ := hj
  have hv : RA.valid (a ⬝ b) := heq ▸ kc.property
  have hkc : kc = Knot.mk' (a ⬝ b) hv := by
    obtain ⟨⟨n, c⟩, hvc⟩ := kc
    exact Knot.mk'_congr heq
  exact hkc ▸ h _ h_nec b hv hx

theorem wand.elim {P Q : HPred M} {k k' : Knot M} {x : M (RawPredAt M k'.level)}
    (h : (P -∗ Q) k)
    (h_nec : necR k k')
    (h_valid : RA.valid (k'.resource ⬝ x))
    (hx : P (Knot.mk' x (RA.valid_op_right _ _ h_valid))) :
    Q (Knot.mk' (k'.resource ⬝ x) h_valid) := by
  obtain ⟨⟨n, r⟩, hvk⟩ := k'
  exact h _ h_nec _ _ (Knot.Join.of_eq (k := Knot.mk' (r ⬝ x) h_valid) rfl) hx

theorem wand_elim_r {P Q : HPred M} : P ∗ (P -∗ Q) ⊢ Q := by
  intro k ⟨k1, k2, hj, hx1, hx2⟩
  exact hx2 _ .refl _ _ hj.symm hx1

theorem wand_elim_l {P Q : HPred M} : (P -∗ Q) ∗ P ⊢ Q :=
  sepConj_comm_mp.trans wand_elim_r

theorem wand_intro_r {P Q R : HPred M} (h : P ∗ Q ⊢ R) : P ⊢ Q -∗ R := by
  intros k hk k' h_nec kx kc hj hx
  exact h _ ⟨k', kx, hj, hpred_necR P h_nec hk, hx⟩

theorem wand_mono {P P' Q Q' : HPred M} (h1 : Q ⊢ P) (h2 : P' ⊢ Q') : P -∗ P' ⊢ Q -∗ Q' := by
  apply wand_intro_r
  apply (sepConj_mono_r h1).trans
  apply wand_elim_l.trans
  exact h2

theorem sepConj_wand_l {P Q R : HPred M} : P ∗ (Q -∗ R) ⊢ Q -∗ P ∗ R := by
  refine wand_intro_r ?_
  refine sepConj_assoc_mp.trans ?_
  refine sepConj_mono_r ?_
  refine wand_elim_l

theorem wand_curry {P Q R : HPred M} : P ∗ Q -∗ R = P -∗ Q -∗ R := by
  apply entails_antisym
  · apply wand_intro_r
    apply wand_intro_r
    apply sepConj_assoc_mp.trans
    exact wand_elim_l
  · apply wand_intro_r
    apply sepConj_assoc_mpr.trans
    apply (sepConj_mono_l wand_elim_l).trans
    exact wand_elim_l

/-! ## The basic update modality -/

theorem bupd_hereditary (P : HPred M) :
    hereditary (fun k : Knot M =>
      ∀ k', necR k k' → ∀ kf kt, Knot.Join k' kf kt → ∃ k2 kt2, Knot.Join k2 kf kt2 ∧ P k2) := by
  intro k k1 hk ⟨m, h_nec, h_ext⟩ k2 h_nec2 kf kt hj
  obtain ⟨k3, h_nec3, h_ext3⟩ := kext_necR_commut h_ext h_nec2
  obtain ⟨kf3, hj3, hf_ext⟩ := hj.kext_left h_ext3
  obtain ⟨k4, kt4, hj4, hP⟩ := hk k3 (Star.trans h_nec h_nec3) kf3 kt hj3
  obtain ⟨k5, hj5, h5⟩ := hj4.symm.kext_left hf_ext
  exact ⟨k5, kt4, hj5.symm, hpred_kext P h5 hP⟩

/-- The basic update modality. -/
def bupd (P : HPred M) : HPred M :=
  ⟨fun k => ∀ k', necR k k' → ∀ kf kt, Knot.Join k' kf kt → ∃ k2 kt2, Knot.Join k2 kf kt2 ∧ P k2,
    bupd_hereditary P⟩

@[inherit_doc] notation:max "|==> " P:max => bupd P

theorem bupd.intro {P : HPred M} {k : Knot M}
    (h : ∀ k', necR k k' →
      ∀ (xf : M (RawPredAt M k'.level)), RA.valid (k'.resource ⬝ xf) →
      ∃ (x : M (RawPredAt M k'.level)) (h_valid : RA.valid (x ⬝ xf)),
        P (Knot.mk' x (RA.valid_op_left _ _ h_valid))) :
    (|==> P) k := by
  intro k' h_nec kf kt hj
  obtain ⟨a, b, heq, rfl, rfl⟩ := hj
  have hv : RA.valid (a ⬝ b) := heq ▸ kt.property
  obtain ⟨x, hx, hP⟩ := h _ h_nec b hv
  exact ⟨_, Knot.mk' (x ⬝ b) hx, Knot.Join.of_eq (k := Knot.mk' (x ⬝ b) hx) rfl, hP⟩

theorem bupd.elim {P : HPred M} {k k' : Knot M}
    (h : (|==> P) k)
    (h_nec : necR k k')
    (xf : M (RawPredAt M k'.level))
    (hv : RA.valid (k'.resource ⬝ xf)) :
    ∃ (x : M (RawPredAt M k'.level)) (h_valid : RA.valid (x ⬝ xf)),
      P (Knot.mk' x (RA.valid_op_left _ _ h_valid)) := by
  obtain ⟨⟨n, r⟩, hvk⟩ := k'
  obtain ⟨k2, ⟨⟨n2, c⟩, hvc⟩, hj2, hP⟩ :=
    h _ h_nec (Knot.mk' xf (RA.valid_op_right _ _ hv)) (Knot.mk' (r ⬝ xf) hv)
      (Knot.Join.of_eq (k := Knot.mk' (r ⬝ xf) hv) rfl)
  obtain ⟨a, b, heq, rfl, hb⟩ := hj2
  cases hb
  exact ⟨a, heq ▸ hvc, hP⟩

theorem bupd_intro {P : HPred M} : P ⊢ |==> P := by
  intro k hk k' h_nec kf kt hj
  exact ⟨k', kt, hj, hpred_necR P h_nec hk⟩

theorem bupd_mono {P Q : HPred M} (h : P ⊢ Q) : |==> P ⊢ |==> Q := by
  intro k hk k' h_nec kf kt hj
  obtain ⟨k2, kt2, hj2, hx⟩ := hk k' h_nec kf kt hj
  exact ⟨k2, kt2, hj2, h _ hx⟩

/-- Iris name; could be _idem too -/
theorem bupd_trans {P : HPred M} : |==> |==> P ⊢ |==> P := by
  intro k hk k' h_nec kf kt hj
  obtain ⟨k2, kt2, hj2, hx⟩ := hk k' h_nec kf kt hj
  exact hx k2 Star.refl kf kt2 hj2

theorem bupd_frame_l {P Q : HPred M} : P ∗ |==> Q ⊢ |==> (P ∗ Q) := by
  intro k h
  apply bupd.intro
  intro k' hnec hf hvalid
  obtain ⟨hQ, hbP, hjk, hQhold, hbPhold⟩ := h
  obtain ⟨_, _, ⟨hQ', hbP', hjk', rfl, rfl⟩, hsQ, hsbP⟩ := necR_op hjk hnec
  have hbP'hold := hpred_necR _ hsbP hbPhold
  have hvinner : RA.valid ((hbP' ⬝ ((hQ' ⬝ hf)))) := by
    rw [← RA.op_assoc hbP' hQ' hf, RA.op_comm hbP' hQ', ← hjk']; exact hvalid
  obtain ⟨h2, hv2, hPhold⟩ :=
    bupd.elim hbP'hold Star.refl ((hQ' ⬝ hf)) hvinner
  have hvtop : RA.valid ((((hQ' ⬝ h2)) ⬝ hf)) := by
    have he : (hQ' ⬝ h2) ⬝ hf = h2 ⬝ (hQ' ⬝ hf) := by
      rw [RA.op_comm hQ' h2]; exact RA.op_assoc h2 hQ' hf
    rw [he]; exact hv2
  exact ⟨(hQ' ⬝ h2), hvtop, sepConj.intro hQ' h2 rfl (hpred_necR _ hsQ hQhold) hPhold⟩

theorem bupd_frame_r {P Q : HPred M} : |==> P ∗ Q ⊢ |==> (P ∗ Q) := by
  refine sepConj_comm_mp.trans ?_
  refine bupd_frame_l.trans ?_
  refine bupd_mono ?_
  refine sepConj_comm_mp

theorem bupd_false_absorb {P Q : HPred M} (h : P ⊢ |==> Falseₕ) :
    P ∗ Q ⊢ |==> Falseₕ := by
  refine (sepConj_mono_l h).trans ?_
  refine bupd_frame_r.trans ?_
  refine bupd_mono ?_
  refine sepConj_comm_mp.trans ?_
  refine sep_weaken_l

theorem bupd_extract_level {Y : HPred M} {k : Knot M} (h : (|==> Y) k) :
    ∃ k', k'.level = k.level ∧ Y k' := by
  have h_valid : RA.valid (k.resource ⬝ (URA.unit : M (RawPredAt M k.level))) := by
    rw [URA.unit_op_right k.resource]; exact k.property
  obtain ⟨x, h_valid', hY⟩ := bupd.elim h .refl _ h_valid
  exact ⟨Knot.mk' x (RA.valid_op_left _ _ h_valid'), rfl, hY⟩

/-! ### The except-0 modality and `∗` / `|==>` -/

theorem later_false_absorb {Q : HPred M} : (▷ Falseₕ ∗ Q) ⊢ (▷ Falseₕ : HPred M) := by
  rintro k ⟨_, _, ⟨h1, h2, hj, rfl, rfl⟩, hl, _⟩
  have h0 := later_false_iff.mp hl
  exact later_false_iff.mpr h0

theorem diamond_sepConj {P Q : HPred M} : (◇ P ∗ ◇ Q) ⊢ ◇ (P ∗ Q) := by
  rintro k ⟨h1, h2, hj, hP, hQ⟩
  rcases hP with hP | hP
  · exact Or.inl (later_false_absorb k ⟨h1, h2, hj, hP, hQ⟩)
  rcases hQ with hQ | hQ
  · exact Or.inl (later_false_absorb k ⟨h2, h1, hj.symm, hQ, hP⟩)
  · exact Or.inr ⟨h1, h2, hj, hP, hQ⟩

theorem diamond_bupd {P : HPred M} : (◇ |==> P) ⊢ |==> (◇ P) := by
  intro k hk
  rcases hk with hl | hb
  · exact bupd_intro k (Or.inl hl)
  · exact bupd_mono HPred.diamond_intro k hb

/-! ### Timeless -/

instance timeless_emp : Timeless (empSep : HPred M) := ⟨later_emp_timeless⟩

instance timeless_sep {P1 P2 : HPred M} [Timeless P1] [Timeless P2] :
    Timeless (P1 ∗ P2) :=
  ⟨by
    refine later_sepConj_mp.trans ?_
    refine (sepConj_mono (later_timeless P1) (later_timeless P2)).trans ?_
    exact diamond_sepConj⟩

/-! ## The persistently modality -/

section Persistently

/-- Lifting of core to worlds -/
def coreW (k : Knot M) : Knot M :=
  ⟨⟨k.level, URA.core k.resource⟩, RA.valid_of_incl (URA.core_incl _) k.property⟩

-- Commutes with aging
theorem age_coreW {k k' : Knot M} (h : age k k') :
    age (coreW k) (coreW k') := by
  obtain ⟨⟨n, φ⟩, hv⟩ := k
  obtain ⟨kv', hv'⟩ := k'
  cases n with
  | zero => simp [age, age1] at h
  | succ m =>
    simp only [age, age1] at h
    cases h
    simp only [age, age1, coreW, Knot.level, Knot.resource, RAFunctor.core_map]

-- Commutes with extension
theorem kext_coreW {k k' : Knot M} (h : kext k k') :
    kext (coreW k) (coreW k') := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨⟨n, x⟩, hv⟩ := k
  obtain ⟨kv', hv'⟩ := k'
  dsimp only [Knot.level, Knot.resource] at hz z
  cases hz
  exact ⟨URA.core (x ⬝ z), congrArg (fun y => (⟨n, y⟩ : RawKnot M))
    (URA.core_mono x z).symm⟩

theorem kext_coreW_self (k : Knot M) : kext (coreW k) k :=
  ⟨k.resource, congrArg (fun y => (⟨k.level, y⟩ : RawKnot M))
    (URA.core_op k.resource).symm⟩

theorem coreW_idem (k : Knot M) : coreW (coreW k) = coreW k := by
  apply Subtype.ext
  obtain ⟨⟨n, φ⟩, h_valid⟩ := k
  show (⟨n, URA.core (URA.core φ)⟩ : RawKnot M) = ⟨n, URA.core φ⟩
  rw [URA.core_idem]

-- TODO explore defining persistently through box, with coreW packaged as a Modality

/-- Persistently -/
def persistently (P : HPred M) : HPred M :=
  ⟨fun k => P (coreW k),
    hereditary_of_age_kext
      (fun _ _ h_age => hpred_age P (age_coreW h_age))
      (fun _ _ h_ext => hpred_kext P (kext_coreW h_ext))⟩

@[inherit_doc] prefix:80 "□" => persistently

theorem persistently_mono {P Q : HPred M} (h : P ⊢ Q) : □ P ⊢ □ Q :=
  fun k => h (coreW k)

theorem persistently_elim {P : HPred M} : □ P ⊢ P :=
  fun k hk => hpred_kext P (kext_coreW_self k) hk

theorem persistently_idem {P : HPred M} : □ P = □ □ P := by
  apply HPred.ext; intro k
  constructor
  · intro hk; show P (coreW (coreW k)); rw [coreW_idem]; exact hk
  · intro hk; show P (coreW k); rw [← coreW_idem]; exact hk

/-! ### □ commutes with pointwise connectives -/

theorem persistently_prop {φ : Prop} : □ (prop φ : HPred M) = prop φ := rfl

theorem persistently_and {P Q : HPred M} : □ (P ∧ₕ Q) = (□ P ∧ₕ □ Q) := rfl

theorem persistently_or {P Q : HPred M} : □ (P ∨ₕ Q) = (□ P ∨ₕ □ Q) := rfl

theorem persistently_ex {α : Sort v} {f : α → HPred M} : □ (∃ₕ x. f x) = (∃ₕ x. □ f x) := rfl

theorem persistently_all {α : Type} {f : α → HPred M} : □ (∀ₕ x. f x) = (∀ₕ x. □ f x) := rfl

theorem persistently_emp : (empSep : HPred M) ⊢ □ empSep := fun _ _ => trivial

structure Persistent (P : HPred M) : Prop where
  intro : P ⊢ □ P
  elim : □ P ⊢ P

theorem persistent_prop {φ : Prop} : Persistent (prop φ : HPred M) where
  intro := entails_refl
  elim := entails_refl

theorem Persistent.and_sep {P Q : HPred M} (hQ : Persistent Q) :
    (P ∧ₕ Q) ⊢ (P ∗ Q) := by
  intro k hk
  obtain ⟨⟨n, φ⟩, hv⟩ := k
  refine sepConj.intro φ (URA.core φ) ?_ hk.1 (hQ.intro _ hk.2)
  rw [RA.op_comm φ (URA.core φ)]
  exact (URA.core_op φ).symm

theorem persistent_persistently {P : HPred M} : Persistent (□ P) where
  intro := entails_of_eq persistently_idem
  elim := persistently_elim

theorem persistently_dup {P : HPred M} : □ P ⊢ □ P ∗ □ P := by
  apply (HPred.and_intro entails_refl entails_refl).trans
  exact persistent_persistently.and_sep

theorem persistently_and_sep {P Q : HPred M} : □ P ∧ₕ □ Q ⊢ □ (P ∗ Q) := by
  rw [persistently_idem (P := P), persistently_idem (P := Q), ← persistently_and]
  apply persistently_mono
  apply persistent_persistently.and_sep.trans
  exact sepConj_mono persistently_elim persistently_elim

theorem persistently_intro' {P Q : HPred M} (h : □ P ⊢ Q) : □ P ⊢ □ Q :=
  (entails_of_eq persistently_idem).trans (persistently_mono h)

theorem persistently_wand_keep {P Q : HPred M} : (P -∗ □ Q) ⊢ (P -∗ (□ Q ∗ P)) :=
  wand_intro_r ((HPred.and_intro sep_weaken_l wand_elim_l).trans
    (persistent_persistently.and_sep.trans sepConj_comm_mp))

theorem Persistent.dup {P : HPred M} (hP : Persistent P) : P ⊢ (P ∗ P) :=
  hP.intro.trans (persistently_dup.trans (sepConj_mono hP.elim hP.elim))

theorem HPred.impl_frame_pure {P : Prop} {Q Y : HPred M} :
    (Q ∗ (prop P →ₕ Y)) ⊢ (prop P →ₕ (Q ∗ Y)) := by
  apply HPred.impl_intro_r
  apply persistent_prop.and_sep.trans
  apply sepConj_assoc_mp.trans
  apply sepConj_mono_r
  apply (HPred.and_intro sep_weaken_r sep_weaken_l).trans
  exact HPred.impl_elim_l

theorem HPred.or_later_frame {P : Prop} {Q Y : HPred M} :
    (Q ∗ ((prop P ∨ₕ ▷ Falseₕ) ∧ₕ Y)) ⊢ ((prop P ∨ₕ ▷ Falseₕ) ∧ₕ (Q ∗ Y)) := by
  rintro k ⟨hq, hy, hj, hQ, hA, hY⟩
  refine ⟨?_, hq, hy, hj, hQ, hY⟩
  cases hA with
  | inl hP => exact Or.inl hP
  | inr hl =>
    have hz : k.level = 0 := hj.level_right.symm.trans (later_false_iff.mp hl)
    exact Or.inr (later_false_iff.mpr hz)

/-! ### `□` and `▷` commute -/

theorem coreW_age {k k2 : Knot M} (h : age (coreW k) k2) :
    ∃ k1, age k k1 ∧ coreW k1 = k2 := by
  obtain ⟨⟨n, φ⟩, hv⟩ := k
  cases n with
  | zero => simp [coreW, age, age1] at h
  | succ m =>
    have hage := age_succ φ hv
    exact ⟨_, hage, Option.some.inj ((age_coreW hage).symm.trans h)⟩

theorem coreW_laterR {k k'' : Knot M} (h : laterR (coreW k) k'') :
    ∃ k', laterR k k' ∧ coreW k' = k'' := by
  induction h with
  | single ha =>
    obtain ⟨k', hak', hc⟩ := coreW_age ha
    exact ⟨k', Plus.single hak', hc⟩
  | tail _ ha ih =>
    obtain ⟨k', hlk', hc⟩ := ih
    subst hc
    obtain ⟨k'', hak'', hc'⟩ := coreW_age ha
    exact ⟨k'', hlk'.tail hak'', hc'⟩

theorem persistently_later {P : HPred M} : ▷ (□ P) ⊢ □ (▷ P) := by
  intro k hk k'' hl
  obtain ⟨k', hl', hc⟩ := coreW_laterR hl
  exact hc ▸ hk k' hl'

/-- **The Löb context is boxed.**  The shape the Hoare-triple Löb sites need:
an `emp`-guarded later of a boxed `X` is itself boxed. -/
theorem loeb_ctx_boxed {X : HPred M} (h : X ⊢ □ X) :
    ((empSep : HPred M) ∧ₕ ▷ X) ⊢ □ ((empSep : HPred M) ∧ₕ ▷ X) := by
  rw [persistently_and]
  apply HPred.and_mono
  · exact persistently_emp
  · exact (HPred.later_mono h).trans persistently_later

end Persistently

/-! ## Iterated separating conjunction -/

/-- Iterated separating conjunction -/
def sepAll (Ps : List (HPred M)) : HPred M := Ps.foldr sepConj empSep

theorem sepAll_nil : sepAll ([] : List (HPred M)) = empSep := rfl

theorem sepAll_cons {P : HPred M} {Ps : List (HPred M)} : sepAll (P :: Ps) = P ∗ sepAll Ps := rfl

theorem sepAll_append {Ps1 Ps2 : List (HPred M)} :
    sepAll (Ps1 ++ Ps2) = sepAll Ps1 ∗ sepAll Ps2 := by
  induction Ps1 with
  | nil => exact sepConj_emp_l.symm
  | cons P Ps1 ih =>
    rw [List.cons_append, sepAll_cons, sepAll_cons, ih]
    exact sepConj_assoc.symm

theorem sepAll_mem_open {P : HPred M} : ∀ {Ps : List (HPred M)}, P ∈ Ps →
    sepAll Ps ⊢ P ∗ (P -∗ sepAll Ps)
  | Q :: Ps, hmem => by
    rcases List.mem_cons.mp hmem with rfl | h
    · show P ∗ sepAll Ps ⊢ P ∗ (P -∗ P ∗ sepAll Ps)
      exact sepConj_mono_r (wand_intro_r sepConj_comm_mp)
    · show Q ∗ sepAll Ps ⊢ P ∗ (P -∗ Q ∗ sepAll Ps)
      refine (sepConj_mono_r (sepAll_mem_open h)).trans ?_
      refine sepConj_assoc_mpr.trans ?_
      refine (sepConj_mono_l sepConj_comm_mp).trans ?_
      refine sepConj_assoc_mp.trans (sepConj_mono_r (wand_intro_r ?_))
      exact sepConj_assoc_mp.trans (sepConj_mono_r wand_elim_l)

end

end Indirection

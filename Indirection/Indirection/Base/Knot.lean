module

public import Indirection.Base.Rel
public import Indirection.Base.RA

@[expose] public section

namespace Indirection

namespace Generic

def RawPredAt (M : Type → Type) [∀ P, URA (M P)] [RAFunctor M] : Nat → Type
  | 0     => PUnit
  | n + 1 => RawPredAt M n × (Res M (RawPredAt M n) → Prop)

def RawKnot (M : Type → Type) [∀ P, URA (M P)] [RAFunctor M] : Type :=
  Σ (n : Nat), M (RawPredAt M n)

def Knot (M : Type → Type) [∀ P, URA (M P)] [RAFunctor M] : Type :=
  {k : RawKnot M // RA.valid k.2}

end Generic

open Generic

def RawPred (M : Type → Type) [∀ P, URA (M P)] [RAFunctor M] : Type :=
  Knot M → Prop

section

universe u v
variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

namespace Generic

def Knot.mk' {n : Nat} (φ : M (RawPredAt M n)) (h : RA.valid φ) :
    Knot M := ⟨⟨n, φ⟩, h⟩

@[reducible] def Knot.level (k : Knot M) : Nat := k.val.1

@[reducible] def Knot.resource (k : Knot M) : M (RawPredAt M k.level) := k.val.2

@[simp] theorem Knot.mk'_level {n : Nat} (φ : M (RawPredAt M n)) (h : RA.valid φ) :
    (Knot.mk' φ h).level = n := rfl

@[simp] theorem Knot.mk'_resource {n : Nat} (φ : M (RawPredAt M n)) (h : RA.valid φ) :
    (Knot.mk' φ h).resource = φ := rfl

theorem Knot.mk'_congr {n : Nat} {a b : M (RawPredAt M n)} {ha : RA.valid a} {hb : RA.valid b}
    (h : a = b) :
    Knot.mk' a ha = Knot.mk' b hb :=
  by cases h; rfl

/-- Validates the paper's presentation of the knot as
`Σ n. Res (RawPredAt n)` (reassociating the pair). -/
def Knot.toSigmaRes (k : Knot M) :
    Σ n : Nat, Res M (RawPredAt M n) :=
  ⟨k.level, ⟨k.resource, k.property⟩⟩

def Knot.ofSigmaRes (p : Σ n : Nat, Res M (RawPredAt M n)) : Knot M :=
  ⟨⟨p.1, p.2.val⟩, p.2.property⟩

theorem Knot.ofSigmaRes_toSigmaRes (k : Knot M) : Knot.ofSigmaRes (Knot.toSigmaRes k) = k := by
  obtain ⟨⟨n, φ⟩, hv⟩ := k
  rfl

theorem Knot.toSigmaRes_ofSigmaRes (p : Σ n : Nat, Res M (RawPredAt M n)) :
    Knot.toSigmaRes (Knot.ofSigmaRes p) = p := by
  obtain ⟨n, φ, hv⟩ := p
  rfl

end Generic

/-! ## Stratification and unstratification -/

/-- Truncates a predicate to its first `n` layers. -/
def stratify : (n : Nat) → RawPred M → RawPredAt M n
  | 0,     _ => ⟨⟩
  | n + 1, P => ⟨stratify n P, fun φ => P (Knot.mk' φ.val φ.property)⟩

/-- Expand a `RawPredAt n` back to a predicate, returning `False` above level `n`. -/
def unstratify : (n : Nat) → RawPredAt M n → RawPred M
  | 0,     _ => fun _k => False
  | n + 1, p => fun k =>
      if k.level < n then unstratify n p.1 k
      else if h : k.level = n then p.2 (h ▸ ⟨k.resource, k.property⟩)
      else False

/-! ### Computation lemmas for `unstratify` -/

@[simp]
theorem unstratify_zero (p : RawPredAt M 0) (k : Knot M) :
    unstratify 0 p k = False := rfl

theorem unstratify_succ_lt {n : Nat} (p : RawPredAt M (n + 1)) (k : Knot M) (h : k.level < n) :
    unstratify (n + 1) p k = unstratify n p.1 k := by
  simp only [unstratify, ite_eq_left h]

theorem unstratify_succ_eq {n : Nat} (p : RawPredAt M (n + 1)) (k : Knot M) (h : k.level = n) :
    unstratify (n + 1) p k = p.2 (h ▸ ⟨k.resource, k.property⟩) := by
  simp only [unstratify, ite_eq_right (by omega : ¬ k.level < n), dite_eq_left h]

theorem unstratify_succ_gt {n : Nat} (p : RawPredAt M (n + 1)) (k : Knot M)
    (h1 : ¬ k.level < n) (h2 : k.level ≠ n) :
    unstratify (n + 1) p k = False := by
  simp only [unstratify, ite_eq_right h1, dite_eq_right h2]

/-! ### Key properties -/

/-- `unstratify n` returns `False` on worlds of level ≥ n. -/
theorem unstratify_ge {n : Nat} (p : RawPredAt M n) (k : Knot M)
    (h : k.level ≥ n) :
    unstratify n p k = False := by
  cases n with
  | zero => rfl
  | succ n => exact unstratify_succ_gt p k (by omega) (by omega)

/-- `stratify n` only depends on the predicate at levels `< n`. -/
theorem stratify_ext {n : Nat} {P Q : RawPred M}
    (h : ∀ k : Knot M, k.level < n → P k = Q k) :
    stratify n P = stratify n Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext
    · exact ih (fun k hlt => h k (Nat.lt_succ_of_lt hlt))
    · funext φ
      exact h (Knot.mk' φ.val φ.property) (Nat.lt_succ_self n)

/-! ### Round-trip lemmas -/

theorem stratify_unstratify : ∀ (n : Nat) (p : RawPredAt M n),
    stratify n (unstratify n p) = p := by
  intro n
  induction n with
  | zero =>
    intro p
    rfl
  | succ n ih =>
    intro ⟨p, f⟩
    apply Prod.ext
    · simp only [stratify]
      have heq : stratify n (unstratify (n + 1) (p, f)) =
                 stratify n (unstratify n p) :=
        stratify_ext (fun k hlt => by
          simp only [unstratify, ite_eq_left hlt])
      rw [heq]
      exact ih p
    · simp only [stratify]
      funext φ
      exact unstratify_succ_eq (p, f) (Knot.mk' φ.val φ.property) rfl

theorem unstratify_stratify : ∀ (n : Nat) (P : RawPred M) (k : Knot M),
    k.level < n → unstratify n (stratify n P) k = P k := by
  intro n
  induction n with
  | zero => intro P k h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rintro P ⟨⟨m, φ⟩, hv⟩ hlt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | h
    · show unstratify (n + 1) (stratify (n + 1) P) (Knot.mk' φ hv) = P (Knot.mk' φ hv)
      rw [unstratify_succ_lt _ (Knot.mk' φ hv) h]
      simp only [stratify]
      exact ih P (Knot.mk' φ hv) h
    · have hmn : n = m := h.symm
      subst hmn
      show unstratify (n + 1) (stratify (n + 1) P) (Knot.mk' φ hv) = P (Knot.mk' φ hv)
      rw [unstratify_succ_eq (stratify (n + 1) P) (Knot.mk' φ hv) rfl]
      rfl

/-! ## approx -/

/-- Truncates a predicate so it returns `False` on worlds of level ≥ n. -/
def approx (n : Nat) (P : RawPred M) : RawPred M :=
  fun k => if k.level < n then P k else False

@[simp]
theorem approx_lt {n : Nat} {P : RawPred M} {k : Knot M}
    (h : k.level < n) :
    approx n P k = P k := by simp [approx, h]

@[simp]
theorem approx_ge {n : Nat} {P : RawPred M} {k : Knot M}
    (h : ¬ k.level < n) :
    approx n P k = False := by simp [approx, h]

theorem approx_unstratify_stratify (n : Nat) :
    (approx n : RawPred M → RawPred M) = unstratify n ∘ stratify n := by
  funext P
  dsimp
  funext k
  simp only [approx]
  by_cases h : k.level < n
  · rw [ite_eq_left h, unstratify_stratify n P k h]
  · rw [ite_eq_right h]
    exact (unstratify_ge _ k (by omega)).symm

/-! ## Aging -/

def age1 : Knot M → Option (Knot M)
  | ⟨⟨0, _⟩, _⟩ => none
  | ⟨⟨_ + 1, φ⟩, hv⟩ => some ⟨⟨_, RAFunctor.map (·.1) φ⟩, RAFunctor.map_valid _ _ hv⟩

def age (k1 k2 : Knot M) : Prop := age1 k1 = some k2

/-! ### Basic properties -/

theorem age_level {k1 k2 : Knot M} (h : age k1 k2) : k2.level + 1 = k1.level := by
  obtain ⟨⟨n, φ⟩, hv⟩ := k1
  cases n with
  | zero => exact absurd h (by simp [age, age1])
  | succ m =>
    simp only [age, age1] at h
    cases h
    rfl

/-- Irreflexive transitive closure of aging (at least one step aged) -/
def laterR : Knot M → Knot M → Prop := Plus age

/-- RTC of `age` -/
def necR : Knot M → Knot M → Prop := Star age

/-! ### Level lemmas for the aging relations -/

theorem laterR_level {k1 k2 : Knot M} (h : laterR k1 k2) : k2.level < k1.level := by
  induction h with
  | single hage => have := age_level hage; omega
  | tail _ hage ih => have := age_level hage; omega

theorem necR_level {k1 k2 : Knot M} (h : necR k1 k2) : k2.level ≤ k1.level := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hage ih => have := age_level hage; omega

theorem necR_of_age_laterR {k1 k2 k3 : Knot M}
    (h_age : age k1 k2)
    (h_later : laterR k1 k3) :
    necR k2 k3 := by
  obtain ⟨k2', h_age', h_nec⟩ := Plus.headDest h_later
  unfold age at h_age h_age'
  exact Option.some.inj (h_age ▸ h_age') ▸ h_nec

/-! ## Resource extension -/

def kext (k1 k2 : Knot M) : Prop :=
  ∃ z : M (RawPredAt M k1.level), k2.val = ⟨k1.level, k1.resource ⬝ z⟩

theorem kext_refl (k : Knot M) : kext k k :=
  ⟨URA.unit, congrArg (fun y => (⟨k.level, y⟩ : RawKnot M))
    (URA.unit_op_right k.resource).symm⟩

theorem kext_of_op {k1 k2 : Knot M} {z : M (RawPredAt M k1.level)}
    (h : k2.val = ⟨k1.level, k1.resource ⬝ z⟩) : kext k1 k2 := ⟨z, h⟩

/-- Extension is inclusion at a fixed level. Validates the
  paper's presentation of `kext`. -/
theorem kext_iff (k1 k2 : Knot M) :
    kext k1 k2 ↔ ∃ h : k1.level = k2.level,
      (h ▸ k1.resource : M (RawPredAt M k2.level)) ≼ k2.resource := by
  obtain ⟨⟨n, φ⟩, hv⟩ := k1
  obtain ⟨⟨n', φ'⟩, hv'⟩ := k2
  constructor
  · rintro ⟨z, hz⟩
    dsimp only [Knot.level, Knot.resource] at hz z
    cases hz
    exact ⟨rfl, z, rfl⟩
  · rintro ⟨h, z, hz⟩
    dsimp only [Knot.level, Knot.resource] at h
    cases h
    dsimp only [Knot.level, Knot.resource] at hz
    exact ⟨z, by dsimp only [Knot.level, Knot.resource]; rw [hz]⟩

theorem kext_level {k1 k2 : Knot M}
    (h : kext k1 k2) :
    k2.level = k1.level := by
  obtain ⟨z, hz⟩ := h
  have hfst := congrArg (fun w : RawKnot M => w.fst) hz
  exact hfst

theorem kext_trans {k1 k2 k3 : Knot M}
    (h1 : kext k1 k2)
    (h2 : kext k2 k3) :
    kext k1 k3 := by
  obtain ⟨⟨n, x1⟩, hv1⟩ := k1
  obtain ⟨kv2, hv2⟩ := k2
  obtain ⟨z1, hz1⟩ := h1
  dsimp only [Knot.level, Knot.resource] at hz1 z1
  cases hz1
  obtain ⟨z2, hz2⟩ := h2
  dsimp only [Knot.level, Knot.resource] at hz2 z2
  obtain ⟨z, hz⟩ := RA.incl_trans (⟨z1, rfl⟩ : x1 ≼ x1 ⬝ z1) (⟨z2, rfl⟩ : x1 ⬝ z1 ≼ _)
  exact ⟨z, by rw [hz2]; exact congrArg (fun y => (⟨n, y⟩ : RawKnot M)) hz⟩

theorem kext_age_commut {k1 k2 k3 : Knot M}
    (hx : kext k1 k2)
    (ha : age k2 k3) :
    ∃ k4, age k1 k4 ∧ kext k4 k3 := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨⟨n, x1⟩, hv1⟩ := k1
  obtain ⟨kv2, hv2⟩ := k2
  dsimp only [Knot.level, Knot.resource] at hz z
  cases hz
  cases n with
  | zero => exact absurd ha (by simp [age, age1])
  | succ m =>
    simp only [age, age1] at ha
    cases ha
    refine ⟨_, rfl, RAFunctor.map (·.1) z, ?_⟩
    dsimp only
    rw [RAFunctor.map_op]

theorem kext_laterR_commut {k1 k2 k3 : Knot M} (hx : kext k1 k2) (hl : laterR k2 k3) :
    ∃ k4, laterR k1 k4 ∧ kext k4 k3 := by
  induction hl with
  | single ha =>
    obtain ⟨w, haw, hxw⟩ := kext_age_commut hx ha
    exact ⟨w, Plus.single haw, hxw⟩
  | tail _ ha ih =>
    obtain ⟨w, hlw, hxw⟩ := ih
    obtain ⟨w', haw', hxw'⟩ := kext_age_commut hxw ha
    exact ⟨w', hlw.tail haw', hxw'⟩

theorem kext_necR_commut {k1 k2 k3 : Knot M}
    (hx : kext k1 k2) (hn : necR k2 k3) :
    ∃ k4, necR k1 k4 ∧ kext k4 k3 := by
  induction hn with
  | refl => exact ⟨k1, .refl, hx⟩
  | tail _ ha ih =>
    obtain ⟨w, hnw, hxw⟩ := ih
    obtain ⟨w', haw', hxw'⟩ := kext_age_commut hxw ha
    exact ⟨w', hnw.tail haw', hxw'⟩

/-! ## Monotonicity relation -/

-- TODO better name
def necR_ext (k1 k2 : Knot M) : Prop :=
  ∃ k3, necR k1 k3 ∧ kext k3 k2

theorem necR_ext_of_necR {k1 k2 : Knot M}
    (h : necR k1 k2) :
    necR_ext k1 k2 :=
  ⟨k2, h, kext_refl k2⟩

theorem necR_ext_of_kext {k1 k2 : Knot M}
    (h : kext k1 k2) :
    necR_ext k1 k2 :=
  ⟨k1, .refl, h⟩

theorem necR_ext_of_age {k1 k2 : Knot M}
    (h : age k1 k2) :
    necR_ext k1 k2 :=
  necR_ext_of_necR (.single h)

theorem necR_ext_refl (k : Knot M) : necR_ext k k :=
  necR_ext_of_necR .refl

theorem necR_ext_trans {k1 k2 k3 : Knot M} (h1 : necR_ext k1 k2) (h2 : necR_ext k2 k3) :
    necR_ext k1 k3 := by
  obtain ⟨m1, hn1, hx1⟩ := h1
  obtain ⟨m2, hn2, hx2⟩ := h2
  obtain ⟨w, hnw, hxw⟩ := kext_necR_commut hx1 hn2
  exact ⟨w, hn1.trans hnw, kext_trans hxw hx2⟩

theorem necR_ext_level {k1 k2 : Knot M} (h : necR_ext k1 k2) : k2.level ≤ k1.level := by
  obtain ⟨m, hn, hx⟩ := h
  have := necR_level hn
  have := kext_level hx
  omega

/-! ## Hereditary predicates -/

/-- Iris' uPred_mono -/
def hereditary (p : Knot M → Prop) : Prop :=
  ∀ k1 k2, p k1 → necR_ext k1 k2 → p k2

def Generic.HPred (M : Type → Type) [∀ P, URA (M P)] [RAFunctor M] :=
  {p : Knot M → Prop // hereditary p}

instance : CoeFun (HPred M) (fun _ => Knot M → Prop) := ⟨Subtype.val⟩

theorem HPred.ext {P Q : HPred M} (h : ∀ k, P k ↔ Q k) : P = Q :=
  Subtype.ext (funext fun k => propext (h k))

theorem hereditary_of_age_kext {p : Knot M → Prop}
    (ha : ∀ k1 k2, age k1 k2 → p k1 → p k2)
    (hx : ∀ k1 k2, kext k1 k2 → p k1 → p k2) :
    hereditary p := by
  rintro k1 k2 hp ⟨m, hn, hext⟩
  refine hx m k2 hext ?_
  clear hext
  induction hn with
  | refl => exact hp
  | tail _ step ih => exact ha _ _ step ih

theorem hpred_mono (P : HPred M) {k1 k2} : necR_ext k1 k2 → P k1 → P k2 :=
  fun h hk => P.2 k1 k2 hk h

theorem hpred_age (P : HPred M) {k1 k2} : age k1 k2 → P k1 → P k2 :=
  fun h => hpred_mono P (necR_ext_of_age h)

theorem hpred_kext (P : HPred M) {k1 k2} : kext k1 k2 → P k1 → P k2 :=
  fun h => hpred_mono P (necR_ext_of_kext h)

theorem hpred_necR (P : HPred M) {k1 k2} : necR k1 k2 → P k1 → P k2 :=
  fun h => hpred_mono P (necR_ext_of_necR h)

/-! ### Entailment -/

def entails (P Q : HPred M) : Prop := ∀ k, P k → Q k
infix:25 " ⊢ " => entails

def bientails (P Q : HPred M) : Prop := (P ⊢ Q) ∧ (Q ⊢ P)
infix:25 " ⊣⊢ " => bientails

@[refl]
theorem entails_refl {P : HPred M} : P ⊢ P := fun _ h => h

theorem entails.trans {P Q R : HPred M} : P ⊢ Q → Q ⊢ R → P ⊢ R :=
  fun hPQ hQR k hP => hQR k (hPQ k hP)

instance : Trans (α := HPred M) entails entails entails where
  trans := entails.trans

theorem entails_of_eq {P Q : HPred M} (h : P = Q) : P ⊢ Q := h ▸ entails_refl

theorem entails_antisym {P Q : HPred M} (h1 : P ⊢ Q) (h2 : Q ⊢ P) : P = Q :=
  HPred.ext fun k => ⟨h1 k, h2 k⟩

/-! ### Modalities -/

/-- `R ;; S ⊆ S ;; R`. -/
def commut (R S : Knot M → Knot M → Prop) : Prop :=
  ∀ x y, R x y → ∀ z, S y z → ∃ w, S x w ∧ R w z

-- TODO drop middle clause?
def valid_rel (R : Knot M → Knot M → Prop) : Prop :=
  commut age R ∧ commut R age ∧ commut kext R

/-- A modality is a relation valid wrt aging -/
def Modality (M : Type → Type) [∀ P, URA (M P)] [RAFunctor M] :=
  {R : Knot M → Knot M → Prop // valid_rel R}

/-- Box modal operator.
  `P` holds at all worlds reachable from `k` via `mo`. -/
def box (mo : Modality M) (P : HPred M) : HPred M :=
  ⟨fun k1 => ∀ k2, mo.1 k1 k2 → P k2,
    hereditary_of_age_kext
      (fun k1 k2 hage hbox k3 h1 =>
        have ⟨w, hmw, haw⟩ := mo.2.1 k1 k2 hage k3 h1
        hpred_age P haw (hbox w hmw))
      (fun k1 k2 hext hbox k3 h1 =>
        have ⟨w, hmw, hxw⟩ := mo.2.2.2 k1 k2 hext k3 h1
        hpred_kext P hxw (hbox w hmw))⟩

theorem box_positive {mo : Modality M} {P Q : HPred M}
    (h : P ⊢ Q) :
    box mo P ⊢ box mo Q :=
  fun _ hbox k' hsucc => h k' (hbox k' hsucc)

/-- `laterR` commutes with `age`. -/
theorem valid_rel_laterR :
    valid_rel (laterR (M := M)) := by
  refine ⟨?left, ?right, fun x y hx z hl => kext_laterR_commut hx hl⟩
  case left =>
    intro x y h_age z h_later
    induction h_later generalizing x with
    | single h_yz =>
      exists y; exact ⟨Plus.single h_age, h_yz⟩
    | tail h_yv h_vz ih =>
      let ⟨w, h_xw, h_wv⟩ := ih x h_age
      refine ⟨_, Plus.tail h_xw h_wv, h_vz⟩
  case right =>
    intro x y h_later z h_age
    induction h_later generalizing z with
    | single h_xy =>
      refine ⟨_, h_xy, Plus.single h_age⟩
    | tail h_xv h_vy ih =>
      let ⟨w, h_xw, h_wv⟩ := ih _ h_vy
      refine ⟨w, h_xw, Plus.tail h_wv h_age⟩

def laterM : Modality M := ⟨laterR, valid_rel_laterR⟩

abbrev HPred.later (P : HPred M) : HPred M := box laterM P
prefix:75 "▷ " => HPred.later

/-! ### A modal logic -/

def prop (φ : Prop) : HPred M := ⟨fun _ => φ, fun _ _ h _ => h⟩

def Trueₕ : HPred M := prop True
def Falseₕ : HPred M := prop False

def HPred.and (P Q : HPred M) : HPred M :=
  ⟨fun k => P k ∧ Q k,
    fun _ _ ⟨hP, hQ⟩ h => ⟨hpred_mono P h hP, hpred_mono Q h hQ⟩⟩

infixl:35 " ∧ₕ " => HPred.and

def HPred.or (P Q : HPred M) : HPred M :=
  ⟨fun k => P k ∨ Q k,
    fun _ _ hPQ h => hPQ.imp (hpred_mono P h) (hpred_mono Q h)⟩

infixl:30 " ∨ₕ " => HPred.or

/-- Kripke implication, quantifying over all future worlds -/
def HPred.impl (P Q : HPred M) : HPred M :=
  ⟨fun k1 => ∀ k2, necR_ext k1 k2 → P k2 → Q k2,
    fun _ _ h hfut k3 hfut2 hP => h k3 (necR_ext_trans hfut hfut2) hP⟩

infixr:25 " →ₕ " => HPred.impl

def HPred.all {α : Sort u} (f : α → HPred M) : HPred M :=
  ⟨fun k => ∀ x, f x k,
    fun _ _ h hfut b => hpred_mono (f b) hfut (h b)⟩

syntax:30 "∀ₕ " ident+ ". " term:30 : term
macro_rules
  | `(∀ₕ $x:ident . $f) => `(HPred.all (fun $x => $f))
  | `(∀ₕ $x:ident $xs:ident $xss:ident* . $f) => `(HPred.all (fun $x => ∀ₕ $xs $xss* . $f))

@[app_unexpander HPred.all]
meta def unexpandHPredAll : Lean.PrettyPrinter.Unexpander
  | `($_ fun $x:ident => ∀ₕ $xs:ident* . $b) => `(∀ₕ $x $xs* . $b)
  | `($_ fun $x:ident => $b) => `(∀ₕ $x . $b)
  | _ => throw ()

def HPred.ex {α : Sort u} (f : α → HPred M) : HPred M :=
  ⟨fun k => ∃ x, f x k,
    fun _ _ ⟨b, hb⟩ hfut => ⟨b, hpred_mono (f b) hfut hb⟩⟩

syntax:30 "∃ₕ " ident+ ". " term:30 : term
macro_rules
  | `(∃ₕ $x:ident . $f) => `(HPred.ex (fun $x => $f))
  | `(∃ₕ $x:ident $xs:ident $xss:ident* . $f) => `(HPred.ex (fun $x => ∃ₕ $xs $xss* . $f))

/-! ### Introduction and elimination rules -/

namespace HPred

/-! #### Pure -/

theorem prop_intro {φ : Prop} {P : HPred M} (hφ : φ) : P ⊢ prop φ :=
  fun _ _ => hφ

theorem prop_elim {φ : Prop} {P : HPred M} (h : φ → Trueₕ ⊢ P) : prop φ ⊢ P :=
  fun k hφ => h hφ k trivial

theorem true_intro {P : HPred M} : P ⊢ Trueₕ :=
  prop_intro trivial

theorem false_elim {P : HPred M} : Falseₕ ⊢ P :=
  fun _ h => h.elim

/-! #### Conjunction -/

theorem and_intro {P Q R : HPred M} (h1 : P ⊢ Q) (h2 : P ⊢ R) : P ⊢ Q ∧ₕ R :=
  fun k hk => ⟨h1 k hk, h2 k hk⟩

theorem and_elim_l {P Q : HPred M} : P ∧ₕ Q ⊢ P := fun _ hk => hk.1

theorem and_elim_r {P Q : HPred M} : P ∧ₕ Q ⊢ Q := fun _ hk => hk.2

theorem and_mono {P1 P2 Q1 Q2 : HPred M}
    (h1 : P1 ⊢ Q1)
    (h2 : P2 ⊢ Q2) :
    P1 ∧ₕ P2 ⊢ Q1 ∧ₕ Q2 :=
  fun k hk => ⟨h1 k hk.1, h2 k hk.2⟩

theorem and_mono_l {P1 P2 Q1 : HPred M} (h : P1 ⊢ Q1) :
    P1 ∧ₕ P2 ⊢ Q1 ∧ₕ P2 :=
  fun k hk => ⟨h k hk.1, hk.2⟩

theorem and_mono_r {P1 P2 Q2 : HPred M}
    (h : P2 ⊢ Q2) :
    P1 ∧ₕ P2 ⊢ P1 ∧ₕ Q2 :=
  fun k hk => ⟨hk.1, h k hk.2⟩

/-! #### Disjunction -/

theorem or_intro_l {P Q : HPred M} :
    P ⊢ P ∨ₕ Q :=
  fun _ => Or.inl

theorem or_intro_r {P Q : HPred M} :
    Q ⊢ P ∨ₕ Q :=
  fun _ => Or.inr

theorem or_elim {P Q R : HPred M}
    (h1 : P ⊢ R)
    (h2 : Q ⊢ R) :
    P ∨ₕ Q ⊢ R :=
  fun k hk => hk.elim (h1 k) (h2 k)

theorem or_mono {P1 P2 Q1 Q2 : HPred M}
    (h1 : P1 ⊢ Q1)
    (h2 : P2 ⊢ Q2) :
    P1 ∨ₕ P2 ⊢ Q1 ∨ₕ Q2 :=
  fun k hk => hk.imp (h1 k) (h2 k)

theorem or_mono_l {P1 P2 Q1 : HPred M}
    (h : P1 ⊢ Q1) :
    P1 ∨ₕ P2 ⊢ Q1 ∨ₕ P2 :=
  fun k hk => hk.imp_left (h k)

theorem or_mono_r {P1 P2 Q2 : HPred M}
    (h : P2 ⊢ Q2) :
    P1 ∨ₕ P2 ⊢ P1 ∨ₕ Q2 :=
  fun k hk => hk.imp_right (h k)

/-! #### Implication -/

theorem impl_intro_r {P Q R : HPred M}
    (h : P ∧ₕ Q ⊢ R) :
    P ⊢ (Q →ₕ R) :=
  fun _ hk k' h_fut hk' => h k' ⟨hpred_mono P h_fut hk, hk'⟩

theorem impl_elim_l {P Q : HPred M} :
    ((P →ₕ Q) ∧ₕ P) ⊢ Q :=
  fun k hk => hk.1 k (necR_ext_refl k) hk.2

theorem impl_mono {P1 P2 Q1 Q2 : HPred M}
    (h1 : Q1 ⊢ P1)
    (h2 : P2 ⊢ Q2) :
    (P1 →ₕ P2) ⊢ (Q1 →ₕ Q2) :=
  fun _ hk k' h_nec hk' => h2 k' (hk k' h_nec (h1 k' hk'))

theorem impl_mono_l {P1 P2 Q1 : HPred M}
    (h : Q1 ⊢ P1) :
    (P1 →ₕ P2) ⊢ (Q1 →ₕ P2) :=
  impl_mono h entails_refl

theorem impl_mono_r {P1 P2 Q2 : HPred M}
    (h : P2 ⊢ Q2) :
    (P1 →ₕ P2) ⊢ (P1 →ₕ Q2) :=
  impl_mono entails_refl h

/-! #### Quantifiers -/

theorem all_intro {α : Type} {P : HPred M} {f : α → HPred M}
    (h : ∀ x, P ⊢ f x) :
    P ⊢ ∀ₕ x. f x :=
  fun k hk x => h x k hk

theorem all_elim {α : Type} {f : α → HPred M} (x : α) :
    ∀ₕ x. f x ⊢ f x :=
  fun _ hk => hk x

theorem all_mono {α : Type} {f g : α → HPred M}
    (h : ∀ x, f x ⊢ g x) :
    ∀ₕ x. f x ⊢ ∀ₕ x. g x :=
  fun k hk x => h x k (hk x)

/-! #### Existential -/

theorem ex_intro {α : Sort v} {f : α → HPred M} (x : α) :
    f x ⊢ ∃ₕ x. f x :=
  fun _ hk => ⟨x, hk⟩

theorem ex_elim {α : Sort v} {f : α → HPred M} {Q : HPred M}
    (h : ∀ x, f x ⊢ Q) :
    ∃ₕ x. f x ⊢ Q :=
  fun k hk => hk.elim fun x => h x k

theorem ex_mono {α : Sort v} {f g : α → HPred M}
    (h : ∀ x, f x ⊢ g x) :
    ∃ₕ x. f x ⊢ ∃ₕ x. g x :=
  fun k hk => hk.elim fun x hk => ⟨x, h x k hk⟩

/-! #### Later -/

theorem later_intro {P : HPred M} : P ⊢ ▷ P :=
  fun _ hk _ h_later => hpred_necR P (Plus.toStar h_later) hk

theorem later_mono {P Q : HPred M} (h : P ⊢ Q) : ▷ P ⊢ ▷ Q :=
  box_positive h

/-! #### Distributing `▷` over other connectives -/

theorem later_and {P Q : HPred M} : ▷ (P ∧ₕ Q) = (▷ P ∧ₕ ▷ Q) := by
  apply HPred.ext; intro k
  constructor
  · intro hk; exact ⟨fun k' h_later => (hk k' h_later).1, fun k' h_later => (hk k' h_later).2⟩
  · intro hk k' h_later; exact ⟨hk.1 k' h_later, hk.2 k' h_later⟩

theorem later_or {P Q : HPred M} : ▷ (P ∨ₕ Q) = (▷ P ∨ₕ ▷ Q) := by
  apply HPred.ext; intro k
  constructor
  · intro hk
    match h_age1 : age1 k with
    | none =>
      left; intro k1 h_later
      obtain ⟨k2, h_age, _⟩ := Plus.headDest h_later
      cases (h_age ▸ h_age1)
    | some k1 =>
      cases hk k1 (Plus.single h_age1) with
      | inl hk1 => exact Or.inl fun k2 h_later => hpred_necR P (necR_of_age_laterR h_age1 h_later) hk1
      | inr hk1 => exact Or.inr fun k2 h_later => hpred_necR Q (necR_of_age_laterR h_age1 h_later) hk1
  · intro hk k' h_later
    exact hk.imp (fun hk => hk k' h_later) (fun hk => hk k' h_later)

theorem later_all {α : Type} {f : α → HPred M} : ▷ (∀ₕ x. f x) = (∀ₕ x. ▷ f x) := by
  apply HPred.ext; intro k
  constructor
  · intro hk x k' h_later; exact hk k' h_later x
  · intro hk k' h_later x; exact hk x k' h_later

theorem later_ex {α : Type} [Inhabited α] {f : α → HPred M} :
    ▷ (∃ₕ x. f x) = (∃ₕ x. ▷ f x) := by
  apply HPred.ext; intro k
  constructor
  · intro hk
    match h_age1 : age1 k with
    | none =>
      refine ⟨default, fun k1 h_later => ?_⟩
      obtain ⟨k2, h_age, _⟩ := Plus.headDest h_later
      cases (h_age ▸ h_age1)
    | some k1 =>
      obtain ⟨x, hk1⟩ := hk k1 (Plus.single h_age1); dsimp at hk1
      exact ⟨x, fun k2 h_later => hpred_necR (f x) (necR_of_age_laterR h_age1 h_later) hk1⟩
  · rintro ⟨x, hk⟩ k' h_later; dsimp at hk
    exact ⟨x, hk k' h_later⟩

/-! ### Induction (Löb / Gödel–Löb) -/

theorem goedel_loeb {P Q : HPred M} (h : Q ∧ₕ ▷ P ⊢ P) : Q ⊢ P := by
  intro k hk
  induction hn : k.level using Nat.strongRecOn generalizing k with
  | ind n ih =>
    apply h k
    refine ⟨hk, fun k' h_later => ?_⟩
    have h_lt : k'.level < n := by
      rw [← hn]
      induction h_later with
      | single h_age => have := age_level h_age; omega
      | tail _ h_age ih_inner => have := age_level h_age; omega
    exact ih k'.level h_lt k' (hpred_necR Q h_later.toStar hk) rfl

theorem loeb {P : HPred M} (h : ▷ P ⊢ P) : Trueₕ ⊢ P := by
  apply goedel_loeb
  intro k ⟨_, h_later⟩
  exact h k h_later

end HPred

/-- Aging a valid world one level. -/
theorem age_succ {n : Nat} (φ : M (RawPredAt M (n + 1))) (h : RA.valid φ) :
    age (Knot.mk' φ h) (Knot.mk' (RAFunctor.map (·.1) φ) (RAFunctor.map_valid _ _ h)) := rfl

/-! ## The except-0 modality -/

-- TODO rename?
/-- The except-0 modality: `P`, or the bottom world -/
def HPred.diamond (P : HPred M) : HPred M := ▷ Falseₕ ∨ₕ P

@[inherit_doc] prefix:75 "◇ " => HPred.diamond

namespace HPred

theorem diamond_intro {P : HPred M} : P ⊢ ◇ P := fun _ h => Or.inr h

theorem later_false_diamond {P : HPred M} : ▷ Falseₕ ⊢ ◇ P :=
  fun _ h => Or.inl h

theorem diamond_mono {P Q : HPred M} (h : P ⊢ Q) : ◇ P ⊢ ◇ Q :=
  fun _ hk => hk.imp id (h _)

theorem diamond_idem {P : HPred M} : ◇ ◇ P = ◇ P := by
  apply HPred.ext; intro k
  exact ⟨fun h => h.elim Or.inl id, fun h => h.imp id Or.inr⟩

theorem diamond_later {P : HPred M} : ◇ ▷ P ⊢ ▷ P :=
  fun _ hk => hk.elim (later_mono false_elim _) id

theorem later_diamond {P : HPred M} : ▷ P ⊢ ◇ ▷ P := diamond_intro

theorem diamond_and {P Q : HPred M} : (◇ P ∧ₕ ◇ Q) ⊢ ◇ (P ∧ₕ Q) := by
  rintro k ⟨h1 | h1, h2 | h2⟩
  · exact Or.inl h1
  · exact Or.inl h1
  · exact Or.inl h2
  · exact Or.inr ⟨h1, h2⟩

theorem diamond_or {P Q : HPred M} : ◇ (P ∨ₕ Q) = (◇ P ∨ₕ ◇ Q) := by
  apply HPred.ext; intro k
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rintro ((h | h) | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- Above the bottom world there is always a strictly later world. -/
theorem exists_laterR_of_ne_zero {k1 : Knot M} (h : k1.level ≠ 0) :
    ∃ k2, laterR k1 k2 := by
  obtain ⟨⟨n, φ⟩, hv⟩ := k1
  cases n with
  | zero => exact absurd rfl h
  | succ m => exact ⟨_, Plus.single (age_succ φ hv)⟩

end HPred

end

section

open Generic

variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

theorem later_false_iff {k : Knot M} : (▷ Falseₕ) k ↔ k.level = 0 := by
  constructor
  · intro h
    by_cases hz : k.level = 0
    · exact hz
    · obtain ⟨k1, hl⟩ := HPred.exists_laterR_of_ne_zero hz
      exact (h k1 hl).elim
  · intro h k1 hl
    have := laterR_level hl
    omega

/-! ### Timelessness -/

class Timeless (P : HPred M) : Prop where
  timeless : ▷ P ⊢ ◇ P

theorem later_timeless (P : HPred M) [Timeless P] : ▷ P ⊢ ◇ P := Timeless.timeless

instance timeless_prop {φ : Prop} : Timeless (prop φ : HPred M) := ⟨by
  intro k hk
  by_cases hz : k.level = 0
  · exact Or.inl (fun k' hl => absurd (laterR_level hl) (by omega))
  · obtain ⟨k', hl⟩ := HPred.exists_laterR_of_ne_zero hz
    exact Or.inr (hk k' hl)⟩

theorem later_timeless_of {P Q : HPred M} [Timeless Q]
    (h : P ⊢ Q) :
    ▷ P ⊢ ◇ Q :=
  entails.trans (HPred.later_mono h) (later_timeless Q)

instance timeless_and {P1 P2 : HPred M} [Timeless P1] [Timeless P2] :
    Timeless (P1 ∧ₕ P2) :=
  ⟨by
    rw [HPred.later_and]
    exact (HPred.and_mono (later_timeless P1) (later_timeless P2)).trans HPred.diamond_and⟩

instance timeless_or {P1 P2 : HPred M} [Timeless P1] [Timeless P2] :
    Timeless (P1 ∨ₕ P2) :=
  ⟨by rw [HPred.later_or, HPred.diamond_or]
      exact HPred.or_mono (later_timeless P1) (later_timeless P2)⟩

instance timeless_ex {α : Type} [Inhabited α] {f : α → HPred M} [∀ x, Timeless (f x)] :
    Timeless (∃ₕ x. f x) := by
  refine ⟨?_⟩
  rw [HPred.later_ex]
  rintro k ⟨x, hk⟩
  exact HPred.diamond_mono (HPred.ex_intro x) k (later_timeless (f x) k hk)

instance timeless_all {α : Type} {f : α → HPred M} [∀ x, Timeless (f x)] :
    Timeless (∀ₕ x. f x) := by
  refine ⟨?_⟩
  rw [HPred.later_all]
  intro k hk
  by_cases hz : k.level = 0
  · exact Or.inl (fun k' hl => absurd (laterR_level hl) (by omega))
  · refine Or.inr fun x => ?_
    cases later_timeless (f x) k (hk x) with
    | inl hl =>
      obtain ⟨k', hl'⟩ := HPred.exists_laterR_of_ne_zero hz
      exact (hl k' hl').elim
    | inr h => exact h

end

end Indirection

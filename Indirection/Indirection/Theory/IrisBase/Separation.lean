module

public import Indirection.Theory.IrisBase.Logic

@[expose] public section

namespace Indirection.Iris

universe u v

variable {M : Type} [UCMRA M]

def sepConj (P Q : UPred M) : UPred M :=
  ⟨fun n x => ∃ x1 x2 : M, ∃ h : x1 ⬝ x2 ≼{n} x.val,
      P n ⟨x1, CMRA.validN_op_left (CMRA.validN_of_includedN h x.property)⟩ ∧
      Q n ⟨x2, CMRA.validN_op_right (CMRA.validN_of_includedN h x.property)⟩, by
    intro n1 n2 x y ⟨x1, x2, hx, hx1, hx2⟩ hle hn
    have h := CMRA.includedN_trans (CMRA.includedN_mono hn hx) hle
    exact ⟨x1, x2, h, P.mono_index hn hx1, Q.mono_index hn hx2⟩⟩

scoped infixr:61 " ∗ " => sepConj

theorem sepConj_comm_mp {P Q : UPred M} : P ∗ Q ⊢ Q ∗ P :=
  fun _ _ ⟨x1, x2, hx, hx1, hx2⟩ => ⟨x2, x1, CMRA.op_comm x1 x2 ▸ hx, hx2, hx1⟩

theorem sepConj_comm {P Q : UPred M} : P ∗ Q = Q ∗ P :=
  entails_antisym sepConj_comm_mp sepConj_comm_mp

theorem sepConj_assoc_mp {P Q R : UPred M} : (P ∗ Q) ∗ R ⊢ P ∗ (Q ∗ R) := by
  intro n x h
  obtain ⟨x1, x2, hx, h1, hx2⟩ := h
  obtain ⟨x3, x4, hy, hx3, hx4⟩ := h1
  have h := CMRA.includedN_trans (CMRA.op_monoN_left x2 hy) hx
  rw [CMRA.op_assoc x3 x4 x2] at h
  exact ⟨x3, x4 ⬝ x2, h, hx3, x4, x2, UCMRA.includedN_refl _, hx4, hx2⟩

theorem sepConj_assoc_mpr {P Q R : UPred M} : P ∗ (Q ∗ R) ⊢ (P ∗ Q) ∗ R := by
  intro n x h
  obtain ⟨x1, x2, hx, hx1, h2⟩ := h
  obtain ⟨x3, x4, hy, hx3, hx4⟩ := h2
  have h := CMRA.op_monoN_left x1 hy
  rw [CMRA.op_comm _ x1, CMRA.op_comm _ x1, ← CMRA.op_assoc x1 x3 x4] at h
  exact ⟨x1 ⬝ x3, x4, CMRA.includedN_trans h hx, ⟨x1, x3, UCMRA.includedN_refl _, hx1, hx3⟩, hx4⟩

theorem sepConj_assoc {P Q R : UPred M} : (P ∗ Q) ∗ R = P ∗ (Q ∗ R) :=
  entails_antisym sepConj_assoc_mp sepConj_assoc_mpr

theorem sepConj_mono {P1 P2 Q1 Q2 : UPred M}
    (h1 : P1 ⊢ Q1)
    (h2 : P2 ⊢ Q2) :
    P1 ∗ P2 ⊢ Q1 ∗ Q2 :=
  fun _ _ ⟨x1, x2, hx, hx1, hx2⟩ => ⟨x1, x2, hx, h1 _ _ hx1, h2 _ _ hx2⟩

theorem sepConj_mono_l {P1 P2 Q1 : UPred M} (h : P1 ⊢ Q1) : P1 ∗ P2 ⊢ Q1 ∗ P2 :=
  sepConj_mono h entails_refl

theorem sepConj_mono_r {P1 P2 Q2 : UPred M} (h : P2 ⊢ Q2) : P1 ∗ P2 ⊢ P1 ∗ Q2 :=
  sepConj_mono entails_refl h

theorem sepConj_ex_l {α : Sort u} {P : UPred M} {f : α → UPred M} : P ∗ (∃ₛ x, f x) = (∃ₛ x, P ∗ f x) :=
  UPred.ext fun _ _ =>
    ⟨fun ⟨x1, x2, hx, hx1, ⟨a, hx2⟩⟩ => ⟨a, x1, x2, hx, hx1, hx2⟩,
      fun ⟨a, x1, x2, hx, hx1, hx2⟩ => ⟨x1, x2, hx, hx1, ⟨a, hx2⟩⟩⟩

theorem sepConj_ex_r {α : Sort u} {f : α → UPred M} {P : UPred M} : (∃ₛ x, f x) ∗ P = (∃ₛ x, f x ∗ P) :=
  UPred.ext fun _ _ =>
    ⟨fun ⟨x1, x2, hx, ⟨a, hx1⟩, hx2⟩ => ⟨a, x1, x2, hx, hx1, hx2⟩,
      fun ⟨a, x1, x2, hx, hx1, hx2⟩ => ⟨x1, x2, hx, ⟨a, hx1⟩, hx2⟩⟩

theorem ex_sep_elim {α : Sort u} {f : α → UPred M} {P Q : UPred M}
    (h : ∀ x, f x ∗ P ⊢ Q) : (∃ₛ x, f x) ∗ P ⊢ Q := by
  rw [sepConj_ex_r]
  exact UPred.ex_elim h

theorem sepConj_all_l {α : Type} {P : UPred M} {f : α → UPred M} : P ∗ (∀ₛ x, f x) ⊢ ∀ₛ x, P ∗ f x :=
  fun _ _ ⟨x1, x2, hx, hx1, hx2⟩ a => ⟨x1, x2, hx, hx1, hx2 a⟩

theorem sepConj_or_l {P Q R : UPred M} : P ∗ (Q ∨ₕ R) = (P ∗ Q ∨ₕ P ∗ R) := by
  apply UPred.ext
  intro n x
  constructor
  · rintro ⟨x1, x2, hx, hx1, hx2 | hx2⟩
    · exact .inl ⟨x1, x2, hx, hx1, hx2⟩
    · exact .inr ⟨x1, x2, hx, hx1, hx2⟩
  · rintro (⟨x1, x2, hx, hx1, hx2⟩ | ⟨x1, x2, hx, hx1, hx2⟩)
    · exact ⟨x1, x2, hx, hx1, .inl hx2⟩
    · exact ⟨x1, x2, hx, hx1, .inr hx2⟩

theorem sepConj_or_r {P Q R : UPred M} : (P ∨ₕ Q) ∗ R = (P ∗ R ∨ₕ Q ∗ R) := by
  rw [sepConj_comm, sepConj_or_l, sepConj_comm (P := R), sepConj_comm (P := R)]

def empSep : UPred M := Trueₕ

scoped notation:max "⌜" P "⌝" => prop P

theorem sep_weaken_r {P Q : UPred M} : P ∗ Q ⊢ P := by
  rintro n x ⟨x1, x2, hx, hx1, hx2⟩
  exact P.mono hx1 (CMRA.includedN_trans (CMRA.includedN_op_left x1 x2) hx) (Nat.le_refl n)

theorem sep_weaken_l {P Q : UPred M} : P ∗ Q ⊢ Q :=
  sepConj_comm_mp.trans sep_weaken_r

theorem sepConj_emp_l_mpr {P : UPred M} : P ⊢ empSep ∗ P :=
  fun _ x hk => ⟨_, x.val, UCMRA.includedN_of_eq (UCMRA.unit_op_left x.val), trivial, hk⟩

theorem sepConj_emp_r_mpr {P : UPred M} : P ⊢ P ∗ empSep :=
  fun _ x hk => ⟨x.val, _, UCMRA.includedN_of_eq (UCMRA.unit_op_right x.val), hk, trivial⟩

theorem sepConj_emp_l {P : UPred M} : empSep ∗ P = P :=
  entails_antisym sep_weaken_l sepConj_emp_l_mpr

theorem sepConj_emp_r {P : UPred M} : P ∗ empSep = P :=
  entails_antisym sep_weaken_r sepConj_emp_r_mpr

theorem later_emp_timeless : ▷ (empSep : UPred M) ⊢ ◇ empSep :=
  fun _ _ _ => Or.inr trivial

theorem sepConj_pure_elim_l {φ : Prop} {P Q : UPred M} (h : φ → P ⊢ Q) : ⌜φ⌝ ∗ P ⊢ Q :=
  fun n x hk => h (sep_weaken_r n x hk) n x (sep_weaken_l n x hk)

theorem sepConj_pure_intro_l {φ : Prop} {P Q : UPred M} (hφ : φ) (h : P ⊢ Q) : P ⊢ ⌜φ⌝ ∗ Q :=
  fun n x hk => ⟨_, x.val, UCMRA.includedN_of_eq (UCMRA.unit_op_left x.val), hφ, h n x hk⟩

theorem and_pure_sep_l {φ : Prop} {P R Q : UPred M} (h : φ → P ∗ R ⊢ Q) :
    (⌜φ⌝ ∧ₕ P) ∗ R ⊢ Q := by
  rintro n x ⟨x1, x2, hx, ⟨hφ, hP⟩, hR⟩
  exact h hφ n x ⟨x1, x2, hx, hP, hR⟩

theorem pure_elim {φ : Prop} {P Q : UPred M} (hφ : P ⊢ ⌜φ⌝) (h : φ → P ⊢ Q) : P ⊢ Q :=
  fun n x hk => h (hφ n x hk) n x hk

theorem later_sepConj_mp {P Q : UPred M} : ▷ (P ∗ Q) ⊢ (▷ P ∗ ▷ Q) := by
  intro n x hk
  cases n with
  | zero =>
    exists x.val, UCMRA.unit, UCMRA.includedN_of_eq (UCMRA.unit_op_right x.val)
    constructor <;>
      exact fun m hm => (Nat.not_lt_zero _ hm).elim
  | succ n =>
    obtain ⟨x1, x2, ⟨z, hx⟩, hP, hQ⟩ := hk n (Nat.lt_succ_self n)
    rw [CMRA.op_assoc] at hx
    obtain ⟨z1, z2, h, h1, h2⟩ := CMRA.extend (CMRA.validN_mono (Nat.le_succ n) x.property) hx
    have hz1 := UCMRA.includedN_of_dist (dist_symm h1)
    have hz2 : x2 ≼{n} z2 := ⟨z, h2⟩
    exact ⟨z1, z2, UCMRA.includedN_of_eq h.symm,
      fun _ hm => P.mono hP (CMRA.includedN_mono (Nat.le_of_lt_succ hm) hz1) (Nat.le_of_lt_succ hm),
      fun _ hm => Q.mono hQ (CMRA.includedN_mono (Nat.le_of_lt_succ hm) hz2) (Nat.le_of_lt_succ hm)⟩

theorem later_sepConj_mpr {P Q : UPred M} : ▷ P ∗ ▷ Q ⊢ ▷ (P ∗ Q) := by
  intro n x ⟨x1, x2, hx, hx1, hx2⟩ m hm
  have h := CMRA.includedN_mono (Nat.le_of_lt hm) hx
  exact ⟨x1, x2, h, hx1 _ hm, hx2 _ hm⟩

theorem later_sepConj {P Q : UPred M} : ▷ (P ∗ Q) = (▷ P ∗ ▷ Q) :=
  entails_antisym later_sepConj_mp later_sepConj_mpr

def wand (P Q : UPred M) : UPred M :=
  ⟨fun n x => ∀ m y, m ≤ n → (h : ✓{m} (x.val ⬝ y)) →
      P m ⟨y, CMRA.validN_op_right h⟩ → Q m ⟨x.val ⬝ y, h⟩, by
    intro n1 n2 x1 x2 hk hle hn m y hm hv hx
    have h := CMRA.op_monoN_left y (CMRA.includedN_mono hm hle)
    have hQ := hk m y (Nat.le_trans hm hn) (CMRA.validN_of_includedN h hv) hx
    exact Q.mono hQ h (Nat.le_refl m)⟩

scoped infixr:60 " -∗ " => wand

theorem wand_elim_r {P Q : UPred M} : P ∗ (P -∗ Q) ⊢ Q := by
  intro n x ⟨x1, x2, hx, hx1, hx2⟩
  rw [CMRA.op_comm x1 x2] at hx
  have h := hx2 n x1 (Nat.le_refl n) (CMRA.validN_of_includedN hx x.property) hx1
  exact Q.mono h hx (Nat.le_refl n)

theorem wand_elim_l {P Q : UPred M} : (P -∗ Q) ∗ P ⊢ Q :=
  sepConj_comm_mp.trans wand_elim_r

theorem wand_intro_r {P Q R : UPred M} (h : P ∗ Q ⊢ R) : P ⊢ Q -∗ R := by
  intro n x hk m y hm hv hx
  exact h _ _ ⟨x.val, y, UCMRA.includedN_refl _, P.mono_index hm hk, hx⟩

theorem wand_mono {P1 P2 Q1 Q2 : UPred M}
    (h1 : Q1 ⊢ P1)
    (h2 : P2 ⊢ Q2) :
    P1 -∗ P2 ⊢ Q1 -∗ Q2 := by
  apply wand_intro_r
  apply (sepConj_mono_r h1).trans
  apply wand_elim_l.trans
  exact h2

theorem sepConj_wand_l {P Q R : UPred M} : P ∗ (Q -∗ R) ⊢ Q -∗ P ∗ R := by
  apply wand_intro_r
  apply sepConj_assoc_mp.trans
  apply sepConj_mono_r
  exact wand_elim_l

theorem wand_curry {P Q R : UPred M} : P ∗ Q -∗ R = P -∗ Q -∗ R := by
  apply entails_antisym
  · apply wand_intro_r
    apply wand_intro_r
    apply sepConj_assoc_mp.trans
    exact wand_elim_l
  · apply wand_intro_r
    apply sepConj_assoc_mpr.trans
    apply (sepConj_mono_l wand_elim_l).trans
    exact wand_elim_l

def bupd (P : UPred M) : UPred M :=
  ⟨fun n x => ∀ m yf, m ≤ n → ✓{m} (x.val ⬝ yf) →
      ∃ y, ∃ h : ✓{m} (y ⬝ yf), P m ⟨y, CMRA.validN_op_left h⟩, by
    intro n1 n2 x1 x2 hk hle hn m yf hm hv
    have h := CMRA.op_monoN_left yf (CMRA.includedN_mono hm hle)
    exact hk m yf (Nat.le_trans hm hn) (CMRA.validN_of_includedN h hv)⟩

scoped notation:max "|==> " P:max => bupd P

theorem bupd_intro {P : UPred M} : P ⊢ |==> P := by
  intro n x hk m yf hm hv
  exact ⟨x.val, hv, P.mono_index hm hk⟩

theorem bupd_mono {P Q : UPred M} (h : P ⊢ Q) : |==> P ⊢ |==> Q := by
  intro n x hk m yf hm hv
  obtain ⟨y, hv2, hx⟩ := hk m yf hm hv
  exact ⟨y, hv2, h _ _ hx⟩

theorem bupd_trans {P : UPred M} : |==> |==> P ⊢ |==> P := by
  intro n x hk m yf hm hv
  obtain ⟨y, hv2, hx⟩ := hk m yf hm hv
  exact hx m yf (Nat.le_refl m) hv2

theorem bupd_frame_l {P Q : UPred M} : P ∗ |==> Q ⊢ |==> (P ∗ Q) := by
  intro n x h m yf hm hvalid
  obtain ⟨x1, x2, hx, hx1, hx2⟩ := h
  have hle := CMRA.op_monoN_left yf (CMRA.includedN_mono hm hx)
  have hvinner : ✓{m} (x2 ⬝ (x1 ⬝ yf)) := by
    rw [← CMRA.op_assoc x2 x1 yf, CMRA.op_comm x2 x1]; exact CMRA.validN_of_includedN hle hvalid
  obtain ⟨y, hv2, hQ⟩ := hx2 m (x1 ⬝ yf) hm hvinner
  have hvtop : ✓{m} ((x1 ⬝ y) ⬝ yf) := by
    rw [CMRA.op_comm x1 y, CMRA.op_assoc y x1 yf]; exact hv2
  exact ⟨x1 ⬝ y, hvtop, x1, y, UCMRA.includedN_refl _, P.mono_index hm hx1, hQ⟩

theorem bupd_frame_r {P Q : UPred M} : |==> P ∗ Q ⊢ |==> (P ∗ Q) := by
  apply sepConj_comm_mp.trans
  apply bupd_frame_l.trans
  apply bupd_mono
  exact sepConj_comm_mp

theorem bupd_false_absorb {P Q : UPred M} (h : P ⊢ |==> Falseₕ) :
    P ∗ Q ⊢ |==> Falseₕ := by
  apply (sepConj_mono_l h).trans
  apply bupd_frame_r.trans
  apply bupd_mono
  apply sepConj_comm_mp.trans
  exact sep_weaken_l

theorem bupd_extract_level {Y : UPred M} {n : Nat} {x : ValidAt M n} (h : (|==> Y) n x) :
    ∃ y : ValidAt M n, Y n y := by
  have h_valid : ✓{n} (x.val ⬝ UCMRA.unit) := by
    rw [UCMRA.unit_op_right x.val]; exact x.property
  obtain ⟨y, h_valid2, hY⟩ := h n _ (Nat.le_refl n) h_valid
  exact ⟨⟨y, CMRA.validN_op_left h_valid2⟩, hY⟩

theorem later_false_absorb {Q : UPred M} : (▷ Falseₕ ∗ Q) ⊢ (▷ Falseₕ : UPred M) := by
  rintro n x ⟨_, _, _, hl, _⟩
  have h0 := later_false_iff.mp hl
  exact later_false_iff.mpr h0

theorem except0_sepConj {P Q : UPred M} : (◇ P ∗ ◇ Q) ⊢ ◇ (P ∗ Q) := by
  rintro n x ⟨x1, x2, hx, hP, hQ⟩
  rcases hP with hP | hP
  · exact Or.inl (later_false_absorb n x ⟨x1, x2, hx, hP, hQ⟩)
  rcases hQ with hQ | hQ
  · exact Or.inl (later_false_absorb n x ⟨x2, x1, CMRA.op_comm x1 x2 ▸ hx, hQ, hP⟩)
  · exact Or.inr ⟨x1, x2, hx, hP, hQ⟩

theorem except0_bupd {P : UPred M} : (◇ |==> P) ⊢ |==> (◇ P) := by
  intro n x hk
  rcases hk with hl | hb
  · exact bupd_intro n x (Or.inl hl)
  · exact bupd_mono UPred.except0_intro n x hb

instance timeless_emp : Timeless (empSep : UPred M) := ⟨later_emp_timeless⟩

instance timeless_sep {P1 P2 : UPred M} [Timeless P1] [Timeless P2] :
    Timeless (P1 ∗ P2) :=
  ⟨by
    apply later_sepConj_mp.trans
    apply (sepConj_mono (later_timeless P1) (later_timeless P2)).trans
    exact except0_sepConj⟩

section Persistently

def persistently (P : UPred M) : UPred M :=
  ⟨fun n x => P n ⟨UCMRA.core x.val, UCMRA.core_validN x.property⟩,
    fun h hle hn => P.mono h (UCMRA.core_includedN hle) hn⟩

scoped prefix:80 "□" => persistently

theorem persistently_mono {P Q : UPred M} (h : P ⊢ Q) : □ P ⊢ □ Q :=
  fun n _ => h n _

theorem persistently_elim {P : UPred M} : □ P ⊢ P :=
  fun n x hk => P.mono hk (CMRA.includedN_trans (CMRA.includedN_op_left _ x.val)
    (UCMRA.includedN_of_eq (UCMRA.core_op x.val))) (Nat.le_refl n)

theorem persistently_idem {P : UPred M} : □ P = □ □ P := by
  apply UPred.ext; intro n x
  constructor
  · intro hk; show P n ⟨UCMRA.core (UCMRA.core x.val), _⟩; simp only [UCMRA.core_idem]; exact hk
  · intro (hk : P n ⟨UCMRA.core (UCMRA.core x.val), _⟩); simp only [UCMRA.core_idem] at hk; exact hk

theorem persistently_prop {φ : Prop} : □ (prop φ : UPred M) = prop φ := rfl

theorem persistently_and {P Q : UPred M} : □ (P ∧ₕ Q) = (□ P ∧ₕ □ Q) := rfl

theorem persistently_or {P Q : UPred M} : □ (P ∨ₕ Q) = (□ P ∨ₕ □ Q) := rfl

theorem persistently_ex {α : Sort v} {f : α → UPred M} : □ (∃ₛ x, f x) = (∃ₛ x, □ f x) := rfl

theorem persistently_all {α : Type} {f : α → UPred M} : □ (∀ₛ x, f x) = (∀ₛ x, □ f x) := rfl

theorem persistently_emp : (empSep : UPred M) ⊢ □ empSep := fun _ _ _ => trivial

structure Persistent (P : UPred M) : Prop where
  intro : P ⊢ □ P
  elim : □ P ⊢ P

theorem persistent_prop {φ : Prop} : Persistent (prop φ : UPred M) where
  intro := entails_refl
  elim := entails_refl

theorem Persistent.and_sep {P Q : UPred M} (hQ : Persistent Q) :
    (P ∧ₕ Q) ⊢ (P ∗ Q) := by
  intro n x hk
  have h := UCMRA.includedN_of_eq (n := n) (UCMRA.core_op x.val)
  rw [CMRA.op_comm (UCMRA.core x.val) x.val] at h
  exact ⟨x.val, UCMRA.core x.val, h, hk.1, hQ.intro _ _ hk.2⟩

theorem persistent_persistently {P : UPred M} : Persistent (□ P) where
  intro := entails_of_eq persistently_idem
  elim := persistently_elim

theorem persistently_dup {P : UPred M} : □ P ⊢ □ P ∗ □ P := by
  apply (UPred.and_intro entails_refl entails_refl).trans
  exact persistent_persistently.and_sep

theorem persistently_and_sep {P Q : UPred M} : □ P ∧ₕ □ Q ⊢ □ (P ∗ Q) := by
  rw [persistently_idem (P := P), persistently_idem (P := Q), ← persistently_and]
  apply persistently_mono
  apply persistent_persistently.and_sep.trans
  exact sepConj_mono persistently_elim persistently_elim

theorem persistently_intro {P Q : UPred M} (h : □ P ⊢ Q) : □ P ⊢ □ Q :=
  (entails_of_eq persistently_idem).trans (persistently_mono h)

theorem persistently_wand_keep {P Q : UPred M} : (P -∗ □ Q) ⊢ (P -∗ (□ Q ∗ P)) :=
  wand_intro_r ((UPred.and_intro sep_weaken_l wand_elim_l).trans
    (persistent_persistently.and_sep.trans sepConj_comm_mp))

theorem Persistent.dup {P : UPred M} (hP : Persistent P) : P ⊢ (P ∗ P) :=
  hP.intro.trans (persistently_dup.trans (sepConj_mono hP.elim hP.elim))

theorem UPred.impl_frame_pure {P : Prop} {Q Y : UPred M} :
    (Q ∗ (prop P →ₕ Y)) ⊢ (prop P →ₕ (Q ∗ Y)) := by
  apply UPred.impl_intro_r
  apply persistent_prop.and_sep.trans
  apply sepConj_assoc_mp.trans
  apply sepConj_mono_r
  apply (UPred.and_intro sep_weaken_r sep_weaken_l).trans
  exact UPred.impl_elim_l

theorem UPred.or_later_frame {P : Prop} {Q Y : UPred M} :
    (Q ∗ ((prop P ∨ₕ ▷ Falseₕ) ∧ₕ Y)) ⊢ ((prop P ∨ₕ ▷ Falseₕ) ∧ₕ (Q ∗ Y)) := by
  rintro n x ⟨x1, x2, hx, hQ, hA, hY⟩
  apply And.intro _ ⟨x1, x2, hx, hQ, hY⟩
  cases hA with
  | inl hP => exact Or.inl hP
  | inr hl =>
    have hz : n = 0 := later_false_iff.mp hl
    exact Or.inr (later_false_iff.mpr hz)

theorem persistently_later {P : UPred M} : ▷ (□ P) ⊢ □ (▷ P) := by
  intro n x hk m hm
  exact hk m hm

theorem loeb_ctx_boxed {X : UPred M} (h : X ⊢ □ X) :
    ((empSep : UPred M) ∧ₕ ▷ X) ⊢ □ ((empSep : UPred M) ∧ₕ ▷ X) := by
  rw [persistently_and]
  apply UPred.and_mono
  · exact persistently_emp
  · exact (UPred.later_mono h).trans persistently_later

end Persistently

def sepAll (Ps : List (UPred M)) : UPred M := Ps.foldr sepConj empSep

theorem sepAll_nil : sepAll ([] : List (UPred M)) = empSep := rfl

theorem sepAll_cons {P : UPred M} {Ps : List (UPred M)} : sepAll (P :: Ps) = P ∗ sepAll Ps := rfl

theorem sepAll_append {Ps1 Ps2 : List (UPred M)} :
    sepAll (Ps1 ++ Ps2) = sepAll Ps1 ∗ sepAll Ps2 := by
  induction Ps1 with
  | nil => exact sepConj_emp_l.symm
  | cons P Ps1 ih =>
    rw [List.cons_append, sepAll_cons, sepAll_cons, ih]
    exact sepConj_assoc.symm

theorem sepAll_mem_open {P : UPred M} : ∀ {Ps : List (UPred M)}, P ∈ Ps →
    sepAll Ps ⊢ P ∗ (P -∗ sepAll Ps)
  | Q :: Ps, hmem => by
    rcases List.mem_cons.mp hmem with rfl | h
    · show P ∗ sepAll Ps ⊢ P ∗ (P -∗ P ∗ sepAll Ps)
      exact sepConj_mono_r (wand_intro_r sepConj_comm_mp)
    · show Q ∗ sepAll Ps ⊢ P ∗ (P -∗ Q ∗ sepAll Ps)
      apply (sepConj_mono_r (sepAll_mem_open h)).trans
      apply sepConj_assoc_mpr.trans
      apply (sepConj_mono_l sepConj_comm_mp).trans
      apply sepConj_assoc_mp.trans (sepConj_mono_r (wand_intro_r _))
      exact sepConj_assoc_mp.trans (sepConj_mono_r wand_elim_l)

end Indirection.Iris

module

public import Indirection.ProgramLogic.IrisRA.Ex
public import Indirection.ProgramLogic.IrisRA.LocalUpdate

@[expose] public section

namespace Indirection.Iris

universe u

def Auth (A : Type u) [UCMRA A] := Option (Ex A) × A

namespace Auth
variable {A : Type u} [UCMRA A]

def dist (n : Nat) (a b : Auth A) : Prop := a.1 ≡{n}≡ b.1 ∧ a.2 ≡{n}≡ b.2

def op (a b : Auth A) : Auth A := (a.1 ⬝ b.1, a.2 ⬝ b.2)

def validN (n : Nat) (a : Auth A) : Prop :=
  match a.1 with
  | none => ✓{n} a.2
  | some (Ex.ex σ) => ✓{n} σ ∧ a.2 ≼{n} σ
  | some Ex.bad => False

def valid (a : Auth A) : Prop := ∀ n, validN n a

def pcore (a : Auth A) : Option (Auth A) :=
  some (none, UCMRA.core a.2)

end Auth

instance instAuthOFE {A : Type u} [UCMRA A] : OFE (Auth A) where
  dist := Auth.dist
  dist_refl n a := ⟨dist_refl n a.1, dist_refl n a.2⟩
  dist_symm h := ⟨dist_symm h.1, dist_symm h.2⟩
  dist_trans h1 h2 := ⟨dist_trans h1.1 h2.1, dist_trans h1.2 h2.2⟩
  dist_mono hm h := ⟨dist_mono hm h.1, dist_mono hm h.2⟩
  eq_of_dist h := Prod.ext (eq_of_dist fun n => (h n).1) (eq_of_dist fun n => (h n).2)

instance instAuthCMRA {A : Type u} [UCMRA A] : CMRA (Auth A) where
  op := Auth.op
  validN := Auth.validN
  valid := Auth.valid
  pcore := Auth.pcore
  op_ne a _ _ h := ⟨CMRA.op_ne a.1 h.1, CMRA.op_ne a.2 h.2⟩
  pcore_ne {n a b c} h hc := by
    obtain rfl : c = (none, UCMRA.core a.2) := (Option.some.inj hc).symm
    exact ⟨(none, UCMRA.core b.2), rfl, trivial, UCMRA.core_ne h.2⟩
  validN_ne {n a b} h hv := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    obtain ⟨h1, h2⟩ := h
    cases a1 with
    | none =>
      cases b1 with
      | none => exact CMRA.validN_ne h2 hv
      | some eb => exact h1.elim
    | some ea =>
      cases b1 with
      | none => exact h1.elim
      | some eb =>
        cases ea with
        | ex σ1 =>
          cases eb with
          | ex σ2 =>
            have h1 : σ1 ≡{n}≡ σ2 := h1
            obtain ⟨hv, d, hd⟩ := hv
            constructor
            · exact CMRA.validN_ne h1 hv
            · exists d
              apply dist_trans (dist_symm h1)
              apply dist_trans hd
              rw [CMRA.op_comm a2, CMRA.op_comm b2]
              exact CMRA.op_ne d h2
          | bad => exact h1.elim
        | bad => exact hv.elim
  valid_iff_validN := Iff.rfl
  validN_mono {n m a} hm h := by
    obtain ⟨a1, a2⟩ := a
    cases a1 with
    | none => exact CMRA.validN_mono hm h
    | some ea =>
      cases ea with
      | ex σ => exact ⟨CMRA.validN_mono hm h.1, CMRA.includedN_mono hm h.2⟩
      | bad => exact h.elim
  op_comm a b := by simp only [Auth.op, CMRA.op_comm]; rfl
  op_assoc a b c := by simp only [Auth.op, CMRA.op_assoc]; rfl
  validN_op_left {n a b} h := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    cases a1 with
    | none =>
      cases b1 with
      | none =>
        simp only [Auth.op, Auth.validN, OptionCMRA.op_none_left] at h ⊢
        exact CMRA.validN_op_left h
      | some eb =>
        cases eb with
        | ex σ =>
          simp only [Auth.op, Auth.validN, OptionCMRA.op_none_left] at h ⊢
          exact CMRA.validN_op_left (CMRA.validN_of_includedN h.2 h.1)
        | bad => exact (show False from h).elim
    | some ea =>
      cases ea with
      | ex σ =>
        cases b1 with
        | none =>
          simp only [Auth.op, Auth.validN, OptionCMRA.op_none_right] at h ⊢
          exact ⟨h.1, CMRA.includedN_trans (CMRA.includedN_op_left a2 b2) h.2⟩
        | some eb => exact (show False from h).elim
      | bad => cases b1 <;> exact (show False from h).elim
  pcore_op {a c} hc := by
    obtain ⟨a1, a2⟩ := a
    obtain rfl : c = (none, UCMRA.core a2) := (Option.some.inj hc).symm
    show ((none : Option (Ex A)) ⬝ a1, UCMRA.core a2 ⬝ a2) = (a1, a2)
    rw [OptionCMRA.op_none_left, UCMRA.core_op]
  pcore_idem {a c} hc := by
    obtain rfl : c = (none, UCMRA.core a.2) := (Option.some.inj hc).symm
    simp only [Auth.pcore, UCMRA.core_idem]
  pcore_mono {a ca} c hc := by
    obtain rfl : ca = (none, UCMRA.core a.2) := (Option.some.inj hc).symm
    obtain ⟨d, hd⟩ := CMRA.pcore_mono c.2 (UCMRA.pcore_eq_core a.2)
    rw [UCMRA.pcore_eq_core] at hd
    exists (none, d)
    show some ((none : Option (Ex A)), UCMRA.core (a.2 ⬝ c.2)) =
        some ((none : Option (Ex A)) ⬝ none, UCMRA.core a.2 ⬝ d)
    rw [OptionCMRA.op_none_left, Option.some.inj hd]
  extend {n a b1 b2} hv h := by
    obtain ⟨a1, a2⟩ := a
    have hv2 : ✓{n} a1 ∧ ✓{n} a2 := by
      cases a1 with
      | none => exact ⟨trivial, hv⟩
      | some ea =>
        cases ea with
        | ex σ => exact ⟨trivial, CMRA.validN_of_includedN hv.2 hv.1⟩
        | bad => exact hv.elim
    obtain ⟨c1, c2, hc, hc1, hc2⟩ := CMRA.extend hv2.1 h.1
    obtain ⟨d1, d2, hd, hd1, hd2⟩ := CMRA.extend hv2.2 h.2
    exact ⟨(c1, d1), (c2, d2), Prod.ext hc hd, ⟨hc1, hd1⟩, ⟨hc2, hd2⟩⟩

namespace Auth
variable {A : Type u} [UCMRA A]

def auth (a : A) : Auth A := (some (Ex.ex a), UCMRA.unit)

def frag (f : A) : Auth A := (none, f)

theorem auth_op_frag (a b : A) :
    (auth a ⬝ frag b) = (some (Ex.ex a), b) := by
  show ((some (Ex.ex a) : Option (Ex A)) ⬝ none, UCMRA.unit ⬝ b) = (some (Ex.ex a), b)
  rw [OptionCMRA.op_none_right, UCMRA.unit_op_left]

theorem update {a b a2 b2 : A}
    (h : LocalUpdate a b a2 b2) :
    (auth a ⬝ frag b) ~~> (· = auth a2 ⬝ frag b2) := by
  intro n c hc
  exists auth a2 ⬝ frag b2, rfl
  rw [auth_op_frag] at hc ⊢
  cases c with
  | none =>
    obtain ⟨hva, d, hd⟩ := hc
    obtain ⟨hva2, hd2⟩ := h n (some d) hva hd
    exact ⟨hva2, d, hd2⟩
  | some cf =>
    obtain ⟨cf1, cf2⟩ := cf
    cases cf1 with
    | none =>
      obtain ⟨hva, d, hd⟩ := hc
      have hd : a ≡{n}≡ b ⬝ cf2 ⬝ d := hd
      rw [CMRA.op_assoc] at hd
      obtain ⟨hva2, hd2⟩ := h n (some (cf2 ⬝ d)) hva hd
      rw [CMRA.opM, ← CMRA.op_assoc] at hd2
      exact ⟨hva2, d, hd2⟩
    | some ec => exact False.elim hc

theorem valid_eq (n : Nat) (a : Auth A) : (✓{n} a) = Auth.validN n a := rfl

theorem auth_valid {a : A} (ha : CMRA.valid a) : CMRA.valid (auth a) :=
  fun n => ⟨CMRA.valid_iff_validN.mp ha n, a, (UCMRA.unit_op_left a).symm ▸ dist_refl n a⟩

theorem auth_op_frag_unit (a : A) : auth a ⬝ frag UCMRA.unit = auth a := by
  rw [auth_op_frag]; rfl

theorem update_alloc {a a2 b2 : A}
    (h : LocalUpdate a UCMRA.unit a2 b2) :
    auth a ~~> (· = auth a2 ⬝ frag b2) := by
  rw [← auth_op_frag_unit a]
  exact update h

end Auth

end Indirection.Iris

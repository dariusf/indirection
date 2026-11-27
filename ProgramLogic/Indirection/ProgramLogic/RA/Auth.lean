module

public import Indirection.ProgramLogic.RA.Ex
public import Indirection.ProgramLogic.RA.LocalUpdate

@[expose] public section

namespace Indirection

universe u

/-! ## Auth RA -/

def Auth (A : Type u) [URA A] := Option (Ex A) × A

namespace Auth
variable {A : Type u} [URA A]

def op (a b : Auth A) : Auth A := (a.1 ⬝ b.1, a.2 ⬝ b.2)

def valid (a : Auth A) : Prop :=
  match a.1 with
  | none => RA.valid a.2
  | some (Ex.ex σ) => RA.valid σ ∧ a.2 ≼ σ
  | some Ex.bad => False

def pcore (a : Auth A) : Option (Auth A) :=
  some (none, URA.core a.2)

end Auth

instance instAuthRA {A : Type u} [URA A] : RA (Auth A) where
  op := Auth.op
  valid := Auth.valid
  pcore := Auth.pcore
  op_comm a b := by simp only [Auth.op, RA.op_comm]; rfl
  op_assoc a b c := by simp only [Auth.op, RA.op_assoc]; rfl
  valid_op_left a b h := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    cases a1 with
    | none =>
      cases b1 with
      | none =>
        simp only [Auth.op, Auth.valid, OptionRA.op_none_left] at h ⊢
        exact RA.valid_op_left _ _ h
      | some eb =>
        cases eb with
        | ex σ =>
          simp only [Auth.op, Auth.valid, OptionRA.op_none_left] at h ⊢
          exact RA.valid_op_left _ _ (RA.valid_of_incl h.2 h.1)
        | bad => exact (show False from h).elim
    | some ea =>
      cases ea with
      | ex σ =>
        cases b1 with
        | none =>
          simp only [Auth.op, Auth.valid, OptionRA.op_none_right] at h ⊢
          exact ⟨h.1, RA.incl_op_left h.2⟩
        | some eb => exact (show False from h).elim
      | bad => cases b1 <;> exact (show False from h).elim
  pcore_op a c hc := by
    obtain ⟨a1, a2⟩ := a
    obtain rfl : c = (none, URA.core a2) := (Option.some.inj hc).symm
    show ((none : Option (Ex A)) ⬝ a1, URA.core a2 ⬝ a2) = (a1, a2)
    rw [OptionRA.op_none_left, URA.core_op]
  pcore_idem a c hc := by
    obtain rfl : c = (none, URA.core a.2) := (Option.some.inj hc).symm
    simp only [Auth.pcore, URA.core_idem]
  pcore_mono a c ca hc := by
    obtain rfl : ca = (none, URA.core a.2) := (Option.some.inj hc).symm
    refine ⟨(none, URA.core (a.2 ⬝ c.2)), rfl, ?_⟩
    show ((none : Option (Ex A)) ⬝ none,
        URA.core a.2 ⬝ URA.core (a.2 ⬝ c.2)) = (none, URA.core (a.2 ⬝ c.2))
    rw [OptionRA.op_none_left, URA.core_mono]

namespace Auth
variable {A : Type u} [URA A]

def auth (a : A) : Auth A := (some (Ex.ex a), URA.unit)

def frag (f : A) : Auth A := (none, f)

theorem auth_op_frag (a b : A) :
    (auth a ⬝ frag b) = (some (Ex.ex a), b) := by
  show ((some (Ex.ex a) : Option (Ex A)) ⬝ none, URA.unit ⬝ b) = (some (Ex.ex a), b)
  rw [OptionRA.op_none_right, URA.unit_op_left]

theorem update {a b a' b' : A}
    (h : LocalUpdate a b a' b') :
    (auth a ⬝ frag b) ~~> (· = auth a' ⬝ frag b') := by
  intro c hc
  refine ⟨_, rfl, ?_⟩
  rw [auth_op_frag] at hc ⊢
  cases c with
  | none =>
    obtain ⟨hva, d, hd⟩ := hc
    obtain ⟨hva', hd'⟩ := h (some d) hva hd
    exact ⟨hva', d, hd'⟩
  | some cf =>
    obtain ⟨cf1, cf2⟩ := cf
    cases cf1 with
    | none =>
      obtain ⟨hva, d, hd⟩ := hc
      obtain ⟨hva', hd'⟩ := h (some (cf2 ⬝ d)) hva (hd.trans (RA.op_assoc b cf2 d))
      exact ⟨hva', d, hd'.trans (RA.op_assoc b' cf2 d).symm⟩
    | some ec => exact False.elim hc

theorem valid_eq (a : Auth A) : RA.valid a = Auth.valid a := rfl

theorem auth_valid {a : A} (ha : RA.valid a) : RA.valid (auth a) :=
  ⟨ha, a, (URA.unit_op_left a).symm⟩

theorem auth_op_frag_unit (a : A) : auth a ⬝ frag URA.unit = auth a := by
  rw [auth_op_frag]; rfl

theorem update_alloc {a a' b' : A}
    (h : LocalUpdate a URA.unit a' b') :
    auth a ~~> (· = auth a' ⬝ frag b') := by
  rw [← auth_op_frag_unit a]
  exact update h

end Auth

end Indirection

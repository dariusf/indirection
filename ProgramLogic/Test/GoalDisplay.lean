import Indirection.ProgramLogic.GoalDisplay
import Indirection.ProgramLogic.Logic.Own

set_option pp.fieldNotation false

namespace Indirection

section GoalDisplayTest
variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

def triple (b : Bool) (P : HPred M) (c : Nat) (Q : Nat → HPred M) (n : Nat := 0) : HPred M :=
  ⌜b = true ∧ c = n⌝ ∗ P ∗ Q c


declare_goal_display Indirection.triple where
  PRE := P
  POST := Q
  FLAG := b hide Bool.false
  LEVEL := n
  CODE := c

variable {P R : HPred M} {Q : Nat → HPred M}

/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : RAFunctor M
P R : HPred M
Q : ℕ → HPred M
h : False
⊢ PRE P
    POST v. Q v ∗ P
    LEVEL 0
    CODE 1
-/
#guard_msgs in
example (h : False) : ⊢ triple false P 1 (fun v => Q v ∗ P) := by
  trace_state
  exact h.elim

/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : RAFunctor M
P R : HPred M
Q : ℕ → HPred M
h : False
⊢ CTX R
    PRE P
    POST Q
    FLAG true
    LEVEL 2
    CODE 1
-/
#guard_msgs in
example (h : False) : R ⊢ triple true P 1 Q 2 := by
  trace_state
  exact h.elim

/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : RAFunctor M
P R : HPred M
Q : ℕ → HPred M
h : False
⊢ CTX R ∗ (P -∗ R) ∗ (∃ₛ x, Q x) ∗ P
    PRE (R ∗ P) ∗ P ∨ₕ R
    POST Q
    LEVEL 0
    CODE 1
-/
#guard_msgs in
example (h : False) :
    R ∗ (P -∗ R) ∗ (∃ₛ x, Q x) ∗ P ⊢ triple false ((R ∗ P) ∗ P ∨ₕ R) 1 Q := by
  trace_state
  exact h.elim

/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : RAFunctor M
P R : HPred M
Q : ℕ → HPred M
h : False
⊢ CTX Q 1000000 ∗
      Q 2000000 ∗
      Q 3000000 ∗
      Q 4000000 ∗
      Q 5000000 ∗
      Q 6000000 ∗
      Q 7000000 ∗
      Q 8000000 ∗
      Q 9000000 ∗
      Q 10000000
    PRE Q 1000000 ∗
        Q 2000000 ∗
        Q 3000000 ∗
        Q 4000000 ∗
        Q 5000000 ∗
        Q 6000000 ∗
        Q 7000000 ∗
        Q 8000000 ∗
        Q 9000000 ∗
        Q 10000000
    POST Q
    LEVEL 0
    CODE 1
-/
#guard_msgs in
example (h : False) :
    Q 1000000 ∗ Q 2000000 ∗ Q 3000000 ∗ Q 4000000 ∗ Q 5000000 ∗ Q 6000000 ∗ Q 7000000 ∗
      Q 8000000 ∗ Q 9000000 ∗ Q 10000000 ⊢
    triple false (Q 1000000 ∗ Q 2000000 ∗ Q 3000000 ∗ Q 4000000 ∗ Q 5000000 ∗ Q 6000000 ∗
      Q 7000000 ∗ Q 8000000 ∗ Q 9000000 ∗ Q 10000000) 1 Q := by
  trace_state
  exact h.elim

/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : RAFunctor M
P R : HPred M
Q : ℕ → HPred M
h : False
⊢ PRE Q 1000000 ∗
      Q 2000000 ∗
      Q 3000000 ∗
      Q 4000000 ∗
      Q 5000000 ∗
      Q 6000000 ∗
      Q 7000000 ∗
      Q 8000000 ∗
      Q 9000000 ∗
      Q 10000000
    POST Q
    LEVEL 0
    CODE 1
-/
#guard_msgs in
example (h : False) :
    ⊢ triple false (Q 1000000 ∗ Q 2000000 ∗ Q 3000000 ∗ Q 4000000 ∗ Q 5000000 ∗ Q 6000000 ∗
      Q 7000000 ∗ Q 8000000 ∗ Q 9000000 ∗ Q 10000000) 1 Q := by
  trace_state
  exact h.elim

/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : RAFunctor M
P R : HPred M
Q : ℕ → HPred M
h : False
⊢ R ⊢ triple false P 1 Q
-/
#guard_msgs in
set_option pp.goal.block false in
example (h : False) : R ⊢ triple false P 1 Q := by
  trace_state
  exact h.elim

/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : RAFunctor M
P R : HPred M
Q : ℕ → HPred M
h : False
⊢ P ⊢ P ∗ ⌜True⌝
-/
#guard_msgs in
example (h : False) : P ⊢ P ∗ ⌜True⌝ := by
  trace_state
  exact h.elim

/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : RAFunctor M
P R : HPred M
Q : ℕ → HPred M
h : False
⊢ ⌜True⌝ ∗ triple false P 1 Q ⊢ P
-/
#guard_msgs in
example (h : False) : ⌜True⌝ ∗ triple false P 1 Q ⊢ P := by
  trace_state
  exact h.elim

/-- error: Indirection.triple has no parameter named missing -/
#guard_msgs in
declare_goal_display Indirection.triple where
  PRE := P
  CODE := missing

/-- error: expected exactly one CODE field -/
#guard_msgs in
declare_goal_display Indirection.triple where
  PRE := P

end GoalDisplayTest

end Indirection

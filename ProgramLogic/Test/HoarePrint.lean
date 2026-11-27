import Indirection.ProgramLogic.HeapLang.Tactics

set_option pp.fieldNotation false

open scoped Classical
open scoped Indirection.LangNotation SepNotation

/-! # Hoare-triple printing -/

namespace Indirection

section PrintTest
variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]
variable {P R : HPred M} {e : Expr} {Q : Val → HPred M} {E : Mask}

/-! ## Nested occurrences: one fitted group -/

/-- info: ⌜True⌝ ∗ {{P}} e {{v. Q v}} : Generic.HPred (GHeap M) -/
#guard_msgs in
#check (⌜True⌝ ∗ {{P}} e {{v. Q v}} : HPred M)

/-- info: ⌜True⌝ ∗ {{P ∗ P}} e {{v. Q v ∗ Q v}} @ E : Generic.HPred (GHeap M) -/
#guard_msgs in
#check (⌜True⌝ ∗ {{P ∗ P}} e {{v. Q v ∗ Q v}} @ E : HPred M)

/--
info: ⌜True⌝ ∗
  {{P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P}}
    e
    {{v. Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v}} : Generic.HPred (GHeap M)
-/
#guard_msgs in
#check (⌜True⌝ ∗ {{P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P}} e
  {{v. Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v}} : HPred M)

/--
info: ⌜True⌝ ∗
  {{P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P}}
    e
    {{v. Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v}}
    @ E : Generic.HPred (GHeap M)
-/
#guard_msgs in
#check (⌜True⌝ ∗ {{P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P}} e
  {{v. Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v}} @ E : HPred M)

/-! ## Root occurrences: the block -/

/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : StdRA M
P R : HPred M
e : Expr
Q : Val → HPred M
E : Mask
h : False
⊢ PRE P
    POST v. Q v
    CODE e
-/
#guard_msgs in
example (h : False) :
    (emp : HPred M) ⊢ {{P}} e {{v. Q v}} := by
  trace_state
  exact h.elim

/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : StdRA M
P R : HPred M
e : Expr
Q : Val → HPred M
E : Mask
h : False
⊢ CTX R
    PRE P
    POST v. Q v ∗ P
    MASK E
    CODE e
-/
#guard_msgs in
example (h : False) :
    R ⊢ {{P}} e {{v. Q v ∗ P}} @ E := by
  trace_state
  exact h.elim

/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : StdRA M
P R : HPred M
e : Expr
Q : Val → HPred M
E : Mask
h : False
⊢ PRE P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P
    POST v. Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v
    CODE e
-/
#guard_msgs in
example (h : False) :
    (emp : HPred M) ⊢
    {{P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗
      P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P ∗ P}} e
    {{v. Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗
      Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v ∗ Q v}} := by
  trace_state
  exact h.elim

/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : StdRA M
P R : HPred M
e : Expr
Q : Val → HPred M
E : Mask
h : False
⊢ PRE P
    POST Q
    CODE e
-/
#guard_msgs in
example (h : False) :
    (emp : HPred M) ⊢ hoare P e Q := by
  trace_state
  exact h.elim

set_option pp.hoare.block false in
/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : StdRA M
P R : HPred M
e : Expr
Q : Val → HPred M
E : Mask
h : False
⊢ emp ⊢ {{P}} e {{v. Q v}}
-/
#guard_msgs in
example (h : False) :
    (emp : HPred M) ⊢ {{P}} e {{v. Q v}} := by
  trace_state
  exact h.elim

/--
trace: M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : StdRA M
P R : HPred M
e : Expr
Q : Val → HPred M
E : Mask
h : False
⊢ P ⊢ P ∗ ⌜True⌝
-/
#guard_msgs in
example (h : False) :
    P ⊢ P ∗ ⌜True⌝ := by
  trace_state
  exact h.elim

/-! ## Round-tripping -/

example : ({{P}} e {{v. Q v}} : HPred M) = hoare P e Q := rfl

example : ({{P}} e {{v. Q v}} @ E : HPred M) = hoare P e Q E := rfl

end PrintTest

end Indirection

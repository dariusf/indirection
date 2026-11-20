import Autosubst2.Deriving

namespace LogRel

open Autosubst2

inductive Tm : Nat → Type
  | var {k} : Idx k → Tm k
  | lam {k} : Bind Tm k → Tm k
  | app {k} : Tm k → Tm k → Tm k
  | loc {k} : Nat → Tm k
  | alloc {k} : Tm k → Tm k
  | deref {k} : Tm k → Tm k
  | update {k} : Tm k → Tm k → Tm k
  | free {k} : Tm k → Tm k

derive_autosubst% Tm

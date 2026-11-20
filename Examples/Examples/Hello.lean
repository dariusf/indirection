import Indirection.Base
import Indirection.ProgramLogic
import Mathlib.Tactic.Ring

open Indirection

#eval hello

example (a b : ℕ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := ProgramLogic.sq_add a b

example (a b : ℕ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring

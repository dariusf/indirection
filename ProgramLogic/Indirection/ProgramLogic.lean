import Indirection.Base
import Mathlib.Tactic.Ring

namespace Indirection.ProgramLogic

theorem sq_add (a b : ℕ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring

end Indirection.ProgramLogic

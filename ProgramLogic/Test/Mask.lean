module

import Indirection.ProgramLogic.Logic.GhostMask

public section

open scoped Classical
open scoped SepLogic

namespace Indirection

/-! ## Masks -/

example : (3 : Loc) ∈ ({3} : Mask) := by decide
example : (3 : Loc) ∉ (∅ : Mask) := by decide
example : (3 : Loc) ∈ (⊤ : Mask) := by decide
example : (3 : Loc) ∈ ((⊤ : Mask) \ {4}) := by decide
example : (4 : Loc) ∉ ((⊤ : Mask) \ {4}) := by decide

/-! ## The disjoint-union RA -/

example : ¬ RA.valid (DisjMask.mask {1} ⬝ DisjMask.mask {1}) :=
  mt DisjMask.valid_op_iff.mp (Mask.disj_singleton_self 1)

end Indirection

import Indirection.ProgramLogic.HeapLang.Lang
import Indirection.ProgramLogic.Heap
import Indirection.ProgramLogic.ML.Notation
import Indirection.ProgramLogic.HoareDisplay

/-! # HeapLang notation and parser -/

namespace Indirection

/-! ## Object language

`open scoped LangNotation` to use. -/

namespace LangNotation

declare_ml_notation (expr := Expr) (val := Val)

ml_syntax:max ppAllowUngrouped &"FAA" "(" e1:ml "," ppHardSpace e2:ml ")" => Lang.Expr.faa e1 e2
ml_syntax:70 ppAllowUngrouped &"fork" ppHardSpace e:ml:max => Lang.Expr.fork e
ml_syntax:66 e1:ml:66 ppHardSpace "*" ppHardSpace e2:ppDedent(ml:67) => Lang.Expr.mul e1 e2
ml_syntax:60 e1:ml:61 ppHardSpace "≤" ppHardSpace e2:ppDedent(ml:61) => Lang.Expr.le e1 e2
ml_syntax:60 e1:ml:61 ppHardSpace "=" ppHardSpace e2:ppDedent(ml:61) => Lang.Expr.eq e1 e2

syntax:60 ml:61 ppHardSpace "<=" ppHardSpace ppDedent(ml:61) : ml

scoped macro_rules
  | `([e1| $e1 <= $e2]) => `(Lang.Expr.le [e1| $e1] [e1| $e2])

end LangNotation

end Indirection

/-! ## Separation logic

`open scoped SepNotation` -/

namespace SepNotation

scoped notation:67 l:68 " ↦ᵥ " v:68 => @Indirection.ptsto Indirection.Val _ _ _ _ l v

@[app_unexpander Indirection.ptsto]
def unexpandPtsto : Lean.PrettyPrinter.Unexpander
  | `($_ $l $v) => `($l ↦ᵥ $v)
  | _ => throw ()

end SepNotation

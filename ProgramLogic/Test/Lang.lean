import Indirection.ProgramLogic.HeapLang.Lang

namespace Indirection

example (w : Val) : Prop := w = .int 3
example {e σ e' σ' fs} : Language.step e σ e' σ' fs ↔ Step e σ e' σ' fs := Iff.rfl
example {K : Frame} {e} : Language.fill K e = K.fill e := rfl

end Indirection

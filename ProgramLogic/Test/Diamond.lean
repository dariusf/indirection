module

public import Indirection.ProgramLogic.Logic.Own

public section

open scoped Classical
open scoped SepLogic

namespace Indirection

section Diamond
variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

example {φ : Prop} : ◇ (prop φ : HPred M) ⊢ (prop φ ∨ₕ ▷ Falseₕ) :=
  fun _ hk => hk.symm

example : ▷ (empSep : HPred M) ⊢ ◇ empSep := later_timeless _
example {φ : Prop} :
    ▷ (HPred.and (prop φ) empSep : HPred M) ⊢ ◇ (HPred.and (prop φ) empSep) :=
  later_timeless _
example {φ : Prop} :
    ▷ ((HPred.and (prop φ) empSep) ∨ₕ (empSep : HPred M)) ⊢
      ◇ ((HPred.and (prop φ) empSep) ∨ₕ empSep) := later_timeless _
example {f : ℕ → HPred M} [∀ n, Timeless (f n)] :
    ▷ (HPred.ex f) ⊢ ◇ (HPred.ex f) := later_timeless _

end Diamond

end Indirection

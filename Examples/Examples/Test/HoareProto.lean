import Indirection.ProgramLogic.HeapLang.Rules
import Indirection.ProgramLogic.HeapLang.Tactics
import Examples.More.HoareProto

set_option pp.fieldNotation false

open scoped Classical
open scoped Indirection.LangNotation SepNotation

namespace Indirection.HoareProtoTest
open Generic

variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

#guard_msgs in
example {l : Loc} :
    ⊢ {{∃ₛ n : ℤ, l ↦ᵥ .int n ∗ ⌜0 ≤ n⌝}} [e| !~l] {{_r. emp}} := by
  hoare_norm with n hn
  hoare_steps
  hoare_step
  xsimpl

/--
warning: unused name `extra`: nothing was introduced for it
-/
#guard_msgs in
example {l : Loc} :
    ⊢ {{∃ₛ n : ℤ, l ↦ᵥ .int n ∗ ⌜0 ≤ n⌝}} [e| !~l] {{_r. emp}} := by
  hoare_norm with n hn extra
  hoare_steps
  hoare_step
  xsimpl

/--
warning: unused name `v`: nothing was introduced for it
-/
#guard_msgs in
example {l : Loc} {w : Val} :
    ⊢ {{l ↦ᵥ w}} [e| let x = 1 in !~l] {{_r. emp}} := by
  hoare_step with v
  hoare_steps
  hoare_step
  xsimpl

/--
warning: unused name `h`: nothing was introduced for it
-/
#guard_msgs in
example {l : Loc} {P Q : HPred M} (hPQ : P ⊢ Q) :
    ⊢ {{P ∗ l ↦ᵥ .int 0}} [e| !~l] {{_r. Q}} := by
  hoare_upd hPQ with h
  hoare_steps
  hoare_step
  xsimpl

/--
warning: unused name `m`: nothing was introduced for it
-/
#guard_msgs in
example {l ι : Loc} :
    ⊢ {{inv ι (∃ₛ n : ℤ, l ↦ᵥ .int n)}} [e| !~l] {{_r. emp}} := by
  hoare_inv ι with n m
  hoare_step
  hoare_step
  xsimpl

/--
info: hoare_step: applied `hoare_load`
---
info: hoare_step: pure step
---
info: hoare_step: the program is a value; the postcondition remains
---
info: hoare_step: dropped the update
-/
#guard_msgs in
example {l : Loc} {v : Val} :
    ⊢ {{l ↦ᵥ v}} [e| let x = !~l in x] {{r. ⌜r = v⌝ ∗ l ↦ᵥ v}} := by
  hoare_step?
  hoare_step?
  hoare_step?
  hoare_step?
  xsimpl

end Indirection.HoareProtoTest

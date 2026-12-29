import Indirection.ProgramLogic.HeapLang.Rules
import Indirection.ProgramLogic.HeapLang.Tactics
import Examples.More.HoareProto

set_option doc.verso true
set_option pp.fieldNotation false

open scoped Classical
open scoped Indirection.LangNotation SepNotation

namespace Indirection.TacticsTutorial
open Generic

variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

/-!
# Tactics for program proofs

This tutorial describes tactics for proving Hoare triples about HeapLang programs.
-/

-- is this really necessary?
open Lean Doc Elab in
@[doc_code_block]
def text (code : StrLit) : DocM (Block ElabInline ElabBlock) :=
  pure (.code code.getString)

/-!
## Design principles

1. *One goal shape.*
   A proof state is a triple, displayed as
   ```text
   ⊢ PRE  P
     POST Q
     CODE e
   ```
   Once the program has finished, it is an entailment.
   No tactic asks for an intermediate postcondition.
2. *Proofs run forwards.*
   Each tactic either executes the next piece of the program or transforms the precondition.
   The precondition is the abstract state of the proof.
3. *Programs are stepped to a value.*
   The last instruction is stepped like any other.
   When the program is a value {lit}`v`, the goal becomes {lit}`PRE ⊢ |={E}=> POST v`.
4. *Updates happen in the precondition.*
   Ghost updates and invariant allocation rewrite part of the precondition.
   Because the final state is also a precondition, they can still be done after the last
   instruction.
5. *The precondition is kept in normal form.*
   Existentials and pure facts move into the Lean context.
   Laters are distributed, and dropped from timeless assertions.
   Updates are performed.
   Every tactic normalises when it starts and when it finishes.
6. *A step strips a later.*
   Assertions still guarded by a later lose the guard when the program takes a step.
7. *Frames are inferred.*
   A step applies a specification with the ramified frame rule, and {tactic}`xsimpl` finds the
   frame.
8. *Entailments use the existing tools.*
   Once only an entailment is left, {tactic}`xsimpl` and {tactic}`grw [h]` finish the proof.
   A connective gets a tactic of its own only when its rule is not a rewrite.
9. *Tactics explain themselves.*
   A failing step says what it tried and what was missing.
-/

/-!
## The tactics

* {tactic}`hoare_step` takes one step of the program.
* {tactic}`hoare_step h` takes one step using the specification {lit}`h`.
* {tactic}`hoare_step?` takes one step and reports what it did.
* {tactic}`hoare_steps` steps until the program has finished or a step fails.
* {tactic}`hoare_norm` normalises the precondition and the program.
* {tactic}`hoare_upd h` applies an entailment or update lemma {lit}`h` to part of the precondition.
* {tactic}`hoare_cases` splits a disjunction in the precondition.
* {tactic}`hoare_inv ι` opens the invariant named {lit}`ι` around the next atomic instruction.
* {tactic}`hoare_loeb` starts a proof about a recursive function by Löb induction.

The tactics {tactic}`hoare_step`, {tactic}`hoare_norm`, {tactic}`hoare_upd h` and
{tactic}`hoare_inv ι` accept a trailing {lit}`with x y` that names what they introduce.

A specification tagged with the attribute {lit}`hoare_spec` is used by {tactic}`hoare_step`
automatically.
-/

/-!
## Stepping

{tactic}`hoare_step` looks at the next expression in evaluation position and does one of four
things.

* A pure step, such as a {lit}`let` with a value, arithmetic, or a conditional on a literal.
* A heap instruction: load, store, allocation, compare-and-set or fetch-and-add.
  The points-to assertion it needs must be in the precondition.
* A function call, described in a later section.
* Finishing, when the program is a value.

The proof below takes the first instruction, a load, then alternates pure and heap steps.
The fifth step is the last instruction.
After it the goal is {lit}`l2 ↦ᵥ v ∗ l1 ↦ᵥ v ⊢ |={⊤}=> (⌜True⌝ ∗ l1 ↦ᵥ v ∗ l2 ↦ᵥ v)`.
The result {lit}`r` has been replaced by the value that was read.
The sixth step drops the update, since no ghost state needs to change, and {tactic}`xsimpl`
proves the entailment that is left.
-/

example {l1 l2 : Loc} {v w : Val} :
    ⊢ {{l1 ↦ᵥ v ∗ l2 ↦ᵥ w}} [e| let x = !~l1 in ~l2 := x; !~l2]
      {{r. ⌜r = v⌝ ∗ l1 ↦ᵥ v ∗ l2 ↦ᵥ v}} := by
  hoare_step
  hoare_step
  hoare_step
  hoare_step
  hoare_step
  hoare_step
  xsimpl

/-!
{tactic}`hoare_steps` repeats {tactic}`hoare_step` while the goal is a triple.
It stops at the update entailment, so that ghost updates can still be made.
It also stops at the first step that fails, and reports an error only if no step was possible.
-/

example {l1 l2 : Loc} {v w : Val} :
    ⊢ {{l1 ↦ᵥ v ∗ l2 ↦ᵥ w}} [e| let x = !~l1 in ~l2 := x; !~l2]
      {{r. ⌜r = v⌝ ∗ l1 ↦ᵥ v ∗ l2 ↦ᵥ v}} := by
  hoare_steps
  hoare_step
  xsimpl

/-!
{tactic}`hoare_step?` reports which of the four things it did.
For the four steps below it prints these messages.

* {lit}`hoare_step: applied hoare_load`
* {lit}`hoare_step: pure step`
* {lit}`hoare_step: the program is a value; the postcondition remains`
* {lit}`hoare_step: dropped the update`
-/

#guard_msgs (drop info) in
example {l : Loc} {v : Val} :
    ⊢ {{l ↦ᵥ v}} [e| let x = !~l in x] {{r. ⌜r = v⌝ ∗ l ↦ᵥ v}} := by
  hoare_step?
  hoare_step?
  hoare_step?
  hoare_step?
  xsimpl

/-!
### Naming what a step introduces

Allocation returns a fresh location.
The step introduces it into the Lean context, and {lit}`with l` names it.
Without a name the variable is inaccessible, and {tactic}`rename_i l` names it afterwards.
A name that nothing is introduced for is reported with a warning.
-/

example :
    ⊢ {{(emp : HPred M)}} [e| let r = ref 5 in !r] {{w. ⌜w = .int 5⌝}} := by
  hoare_step with l
  hoare_steps
  hoare_step
  xsimpl

/-!
## Function calls

For a function applied to a value, {tactic}`hoare_step` tries the following in order.

1. The specification passed to it, if there is one.
2. A Löb induction hypothesis in the precondition.
3. Specifications tagged {lit}`hoare_spec`.
4. Unfolding the function and taking the beta step.

A function is proved correct once.
In the proof of its own specification nothing is registered yet, so the first step unfolds it.
-/

def incr : Val :=
  [v| fun l -> let x = !l in l := x + 1]

theorem incr_spec {l : Loc} {n : ℤ} :
    ⊢ {{l ↦ᵥ .int n}} [e| ~incr ~l] {{_r. l ↦ᵥ .int (n + 1)}} := by
  hoare_steps
  hoare_step
  xsimpl

/-!
A caller passes the specification to {tactic}`hoare_step h`.
The specification is applied to whichever expression in evaluation position it fits, and the
rest of the precondition is framed.
-/

example {l : Loc} {n : ℤ} :
    ⊢ {{l ↦ᵥ .int n}} [e| ~incr ~l; !~l] {{r. ⌜r = .int (n + 1)⌝ ∗ l ↦ᵥ .int (n + 1)}} := by
  hoare_step incr_spec
  hoare_steps
  hoare_step
  xsimpl

/-!
Tagging the specification makes this automatic.
-/

attribute [hoare_spec] incr_spec

example {l : Loc} {n : ℤ} :
    ⊢ {{l ↦ᵥ .int n}} [e| ~incr ~l; ~incr ~l; !~l]
      {{r. ⌜r = .int (n + 1 + 1)⌝ ∗ l ↦ᵥ .int (n + 1 + 1)}} := by
  hoare_steps
  hoare_step
  xsimpl

/-!
A function with no specification is unfolded in place.
After the step below the program is {lit}`~l := 0; !~l`.

{tactic}`hoare_steps` unfolds non-recursive functions as well.
It does not unfold a recursive function, except directly after {tactic}`hoare_loeb`, because it
would never stop.
-/

def setZero : Val :=
  [v| fun l -> l := 0]

example {l : Loc} {v : Val} :
    ⊢ {{l ↦ᵥ v}} [e| ~setZero ~l; !~l] {{r. ⌜r = .int 0⌝ ∗ l ↦ᵥ .int 0}} := by
  hoare_step
  hoare_steps
  hoare_step
  xsimpl

/-!
## Normalisation

{tactic}`hoare_norm` puts the precondition in normal form.
The other tactics call it when they start and when they finish, so it is rarely written.
It is useful on its own for naming what it introduces, or after a Lean tactic such as
{tactic}`unfold f` has exposed new structure.

Here it introduces the existential as {lit}`n` and the pure fact as {lit}`hn`, leaving
{lit}`l ↦ᵥ ↑n` as the precondition.
The proof ends with an existential on the right.
{name}`HPred.ex_intro` chooses its witness, and the pure fact that {tactic}`xsimpl` leaves is
closed by hand.
-/

example {l : Loc} :
    ⊢ {{∃ₛ n : ℤ, l ↦ᵥ .int n ∗ ⌜0 ≤ n⌝}} [e| !~l]
      {{r. ∃ₛ n : ℤ, ⌜r = .int n ∧ 0 ≤ n⌝}} := by
  hoare_norm with n hn
  hoare_step
  hoare_step
  grw [← HPred.ex_intro n]
  xsimpl
  exact ⟨rfl, hn⟩

/-!
A later is dropped from a timeless assertion.
Points-to assertions are timeless, so the load below can go ahead.
-/

example {l : Loc} {v : Val} :
    ⊢ {{▷ (l ↦ᵥ v)}} [e| !~l] {{r. ⌜r = v⌝}} := by
  hoare_norm
  hoare_step
  hoare_step
  xsimpl

/-!
An update in the precondition is performed.
Rewriting the precondition forwards with an update lemma leaves {lit}`|==> Q` there, and
normalisation turns it into {lit}`Q`.
This applies to an update whose mask matches the goal.
An update that changes the mask is left alone.
-/

example {l : Loc} {P Q : HPred M} (h : P ⊢ |==> Q) :
    ⊢ {{P ∗ l ↦ᵥ .int 0}} [e| !~l] {{_r. Q}} := by
  grw [h]
  hoare_norm
  hoare_step
  hoare_step
  xsimpl

/-!
## Ghost updates

{tactic}`hoare_upd h` takes a lemma {lit}`h` whose conclusion is an entailment, a basic update or
a fancy update.
It finds the left-hand side of {lit}`h` in the precondition, in any order, and replaces it with
the right-hand side.
{tactic}`grw [h]` does the same when the left-hand side appears exactly as stated.

The lemma below allocates an invariant.
-/

theorem inv_alloc {P : HPred M} {E : Mask} : P ⊢ |={E}=> (∃ₛ ι, inv ι P) :=
  HPred.later_intro.trans ownInv_alloc

/-!
The invariant must mention the new location, which exists only after the allocation, and the
allocation is the last instruction.
So the update is made in the final state.
After the first step the goal is an update entailment with {lit}`l ↦ᵥ 0` on the left.
{tactic}`hoare_upd h` turns that into {lit}`inv ι (l ↦ᵥ 0)`, naming the invariant {lit}`ι`.

The assertion {lit}`P` is given explicitly.
When the left-hand side of a lemma is a variable, the tactic cannot tell which part of the
precondition is meant, and gives it everything.
-/

example :
    ⊢ {{(emp : HPred M)}} [e| ref 0]
      {{r. ∃ₛ l, ⌜r = .loc l⌝ ∗ ∃ₛ ι, inv ι (l ↦ᵥ .int 0)}} := by
  hoare_step with l
  hoare_upd (inv_alloc (P := l ↦ᵥ .int 0)) with ι
  hoare_step
  xsimpl

/-!
A plain entailment is accepted too.
-/

example {l : Loc} {P Q : HPred M} (h : P ⊢ Q) :
    ⊢ {{P ∗ l ↦ᵥ .int 0}} [e| !~l] {{_r. Q}} := by
  hoare_upd h
  hoare_step
  hoare_step
  xsimpl

/-!
## Case analysis

{tactic}`hoare_cases` splits the first disjunction in the precondition into two goals.
Disjunctions are not split by normalisation, because that would branch the proof.
-/

example {l : Loc} :
    ⊢ {{l ↦ᵥ .int 0 ∨ₕ l ↦ᵥ .int 1}} [e| !~l] {{r. ⌜r = .int 0 ∨ r = .int 1⌝}} := by
  hoare_cases
  · hoare_step
    hoare_step
    xsimpl
    simp
  · hoare_step
    hoare_step
    xsimpl
    simp

/-!
## Invariants

{tactic}`hoare_inv ι` opens the invariant {lit}`inv ι I` around the next instruction, which must
be atomic.
The body {lit}`I` joins the precondition under a later, and normalisation then exposes its
contents.
A copy of {lit}`inv ι I` stays in the precondition, since it is persistent.

The postcondition becomes {lit}`I` together with the weakest precondition of the rest of the
program.
The proof has three phases.

1. Step the atomic instruction.
   The goal becomes an update entailment whose right-hand side starts with {lit}`I`.
2. Make {lit}`I` hold again.
3. Call {tactic}`hoare_step`.
   It finds {lit}`I` in the precondition, closes the invariant and resumes the program.

In the first example the instruction only reads, so the second phase is empty.
Variables introduced from the body, here {lit}`n` and {lit}`hn`, stay in scope after the invariant
is closed.
-/

example {l ι : Loc} :
    ⊢ {{inv ι (∃ₛ n : ℤ, l ↦ᵥ .int n ∗ ⌜0 ≤ n⌝)}} [e| let x = !~l in x + 1]
      {{r. ∃ₛ k : ℤ, ⌜r = .int k ∧ 1 ≤ k⌝}} := by
  hoare_inv ι with n hn
  hoare_step
  hoare_step
  hoare_steps
  hoare_step
  grw [← HPred.ex_intro (n + 1)]
  xsimpl
  exact ⟨rfl, by omega⟩

/-!
When the atomic instruction is the whole program, there is nothing to resume.
The second {tactic}`hoare_step` below drops the update, and the invariant is re-established in the
final entailment.
The location now holds {lit}`n + 1`, so the pure part of the body is a new obligation.
-/

example {l ι : Loc} :
    ⊢ {{inv ι (∃ₛ n : ℤ, l ↦ᵥ .int n ∗ ⌜0 ≤ n⌝)}} [e| FAA(~l, 1)] {{_r. emp}} := by
  hoare_inv ι with n hn
  hoare_step
  hoare_step
  xsimpl
  omega

/-!
## Recursion

{tactic}`hoare_loeb` adds the triple being proved to the precondition, under a later.
The first step unfolds the function and strips the later.
From then on a recursive call is discharged by the hypothesis, like a call to any function with a
specification.

The function below reads a location until it is nonzero.
After {tactic}`hoare_steps` the program is a conditional on {lit}`n`, which no tactic can decide,
so the proof splits on it.
When {lit}`n` is zero the function calls itself and the hypothesis applies.
-/

def wait : Val :=
  [v| rec wait l -> let x = !l in ifz x then wait l else ()]

example {l : Loc} {n : ℤ} :
    ⊢ {{l ↦ᵥ .int n}} [e| ~wait ~l] {{_r. l ↦ᵥ .int n}} := by
  hoare_loeb
  hoare_steps
  by_cases hn : n = 0
  · subst hn
    hoare_steps
    hoare_step
    xsimpl
  · hoare_steps
    hoare_step
    xsimpl

/-!
When the recursive call changes an argument, the hypothesis must hold for every value of it.
{tactic}`hoare_loeb generalizing m` quantifies the hypothesis over {lit}`m`.
A step on a conditional succeeds when a hypothesis in the context, here {lit}`hm`, says the
scrutinee is nonzero.
-/

def countdown : Val :=
  [v| rec go n -> ifz n then () else go (n + -1)]

example {m : ℤ} {R : HPred M} :
    ⊢ {{R}} [e| ~countdown ~m] {{_r. R}} := by
  hoare_loeb generalizing m
  hoare_steps
  by_cases hm : m = 0
  · subst hm
    hoare_steps
    hoare_step
    xsimpl
  · hoare_steps
    hoare_step
    xsimpl

/-!
## Entailments

When the program has finished, the goal is an entailment, and no {lit}`hoare` tactic applies.
The introduction rules of the connectives on the right are used as backward rewrites.

* {name}`fupd_intro` drops an update.
* {name}`HPred.or_intro_l` and {name}`HPred.or_intro_r` choose a disjunct.
* {name}`HPred.later_intro` drops a later.
* {name}`HPred.ex_intro` chooses a witness.

Each rewrite acts on the first match on the right-hand side.
{tactic}`xsimpl` then cancels what remains.
-/

example {l : Loc} {R : HPred M} :
    l ↦ᵥ .int 1 ∗ R ⊢ |={⊤}=> ((l ↦ᵥ .int 0 ∗ R ∨ₕ l ↦ᵥ .int 1) ∗ ▷ R) := by
  grw [← fupd_intro, ← HPred.or_intro_r, ← HPred.later_intro]

/-!
## When a step fails

{tactic}`hoare_step` reports why it could not proceed.

* The precondition of a specification was not found.
  The message shows the obligation that was left.
  If the missing assertion is inside an invariant, open it with {tactic}`hoare_inv ι`.
* There is no specification for a call.
  Pass one, tag one, or use {tactic}`hoare_loeb` for a recursive function.
* The scrutinee of a conditional or a match is not a literal.
  Split on it in Lean first.
* The program has finished.
  Close the entailment with {tactic}`xsimpl`.

## Limitations

* A specification whose precondition is a variable is given the whole precondition unless the
  variable is instantiated explicitly.
* Persistent assertions are kept automatically only for an opened invariant and for the Löb
  hypothesis.
  Others must be duplicated by hand before they are consumed.
* {lit}`fork` is not automated.
  Split the precondition and apply {name}`hoare_fork_bind`.
* {tactic}`hoare_loeb generalizing m` generalises one variable.
* Normalisation may simplify the postcondition, for example turning a trivial equation into
  {lit}`True`.
-/

end Indirection.TacticsTutorial

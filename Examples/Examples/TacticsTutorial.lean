import Indirection.ProgramLogic.HeapLang.Rules
import Indirection.ProgramLogic.HeapLang.Tactics
import Examples.More.HoareProto

-- collapse: Setup
set_option doc.verso true
set_option pp.fieldNotation false

open scoped Classical
open scoped Indirection.LangNotation SepNotation

namespace Indirection.TacticsTutorial
open Generic

variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

-- is this really necessary?
open Lean Doc Elab in
@[doc_code_block]
def text (code : StrLit) : DocM (Block ElabInline ElabBlock) :=
  pure (.code code.getString) -- end collapse

/-!
# Tactics for program proofs

This tutorial describes tactics for proving Hoare triples about HeapLang programs.
-/

/-!
## Design principles

1. *Tactics work on triple goals* {lit}`hoare`, which are shown as
   ```text
   ⊢ PRE  P
     POST Q
     CODE e
   ```
2. *Proofs are carried out by forward symbolic execution.*
   The precondition serves as the abstract state.
   Tactics execute the next redex in the program against it or perform ghost updates there.
3. *The abstract state is kept in normal form by the tactics.*
4. *Separation logic reasoning is delegated to {tactic}`xsimpl`.*
5. *Existing tactics like {tactic}`grw` are preferred over bespoke ones.*
6. *Tactics print explanations and have good error messages.*
-/

/-!
## The tactics

- {tactic}`hoare_step` symbolically executes the program by one step.
- {tactic}`hoare_step?` prints the rule used.
- {tactic}`hoare_step h` takes a step using the specification {lit}`h`.
- {tactic}`hoare_steps` executes until the program is a value or a step fails.
- {tactic}`hoare_norm` normalises the abstract state and the program.
- {tactic}`hoare_upd h` applies an entailment or update lemma {lit}`h` to part of the precondition.
- {tactic}`hoare_cases` splits a disjunction in the precondition.
- {tactic}`hoare_inv ι` opens the invariant named {lit}`ι` around the next atomic instruction.
- {tactic}`hoare_loeb` starts a proof about a recursive function by Löb induction.

{tactic}`hoare_step`, {tactic}`hoare_norm`, {tactic}`hoare_upd h` and
{tactic}`hoare_inv ι` allow naming introduced terms using a trailing {lit}`with x y`.

A specification tagged with the attribute {lit}`hoare_spec` is used by {tactic}`hoare_step` automatically.
-/

/-!
## Stepping

{tactic}`hoare_step` handles the following:

* Pure steps, e.g. {lit}`let` and conditions with a value, arithmetic.
* Heap steps, e.g. load, store, CAS. Note that the preconditions of these have to be met.
* Function calls (using the ramified frame rule, and frame inference)
* Applications of the bind rule to focus a redex
-/

example {l1 l2 : Loc} {v w : Val} :
    ⊢ {{l1 ↦ᵥ v ∗ l2 ↦ᵥ w}}
        [e| let x = !~l1 in ~l2 := x; !~l2]
      {{r. ⌜r = v⌝ ∗ l1 ↦ᵥ v ∗ l2 ↦ᵥ v}} := by
  hoare_step
  hoare_step
  hoare_step
  hoare_step
  hoare_step
  hoare_step
  xsimpl

/-!
{tactic}`hoare_steps` repeats {tactic}`hoare_step` until the goal is no longer a triple (e.g. an update entailment), a step fails, or no step is possible.
-/

example {l1 l2 : Loc} {v w : Val} :
    ⊢ {{l1 ↦ᵥ v ∗ l2 ↦ᵥ w}}
        [e| let x = !~l1 in ~l2 := x; !~l2]
      {{r. ⌜r = v⌝ ∗ l1 ↦ᵥ v ∗ l2 ↦ᵥ v}} := by
  hoare_steps
  hoare_step
  xsimpl

/-!
{tactic}`hoare_step?` prints what kind of step was taken.
-/

/--
info: hoare_step: applied `hoare_load`
---
info: hoare_step: pure step
---
info: hoare_step: value
---
info: hoare_step: dropped update
-/
#guard_msgs in
example {l : Loc} {v : Val} :
    ⊢ {{l ↦ᵥ v}}
        [e| let x = !~l in x]
      {{r. ⌜r = v⌝ ∗ l ↦ᵥ v}} := by
  hoare_step?
  hoare_step?
  hoare_step?
  hoare_step?
  xsimpl

/-!
### Naming what a step introduces

Steps like allocation produce a fresh location.
These fresh values can be named using {lit}`with l`, or using {tactic}`rename_i l` afterwards.
-/

example :
    ⊢ {{(emp : HPred M)}}
        [e| let r = ref 5 in !r]
      {{w. ⌜w = .int 5⌝}} := by
  hoare_step with l
  hoare_steps
  hoare_step
  xsimpl

/-!
## Function calls

For function calls, {tactic}`hoare_step` tries the following in order.

1. The specification passed to it, if there is one
2. A Löb induction hypothesis in the precondition
3. Specifications tagged with {lit}`hoare_spec`
4. Unfolding the function and taking the beta step
-/

def incr : Val :=
  [v| fun l -> let x = !l in l := x + 1]

theorem incr_spec {l : Loc} {n : ℤ} :
    ⊢ {{l ↦ᵥ .int n}}
        [e| ~incr ~l]
      {{_r. l ↦ᵥ .int (n + 1)}} := by
  hoare_steps
  hoare_step
  xsimpl

/-!
A specification can be passed using {tactic}`hoare_step h`.
-/

example {l : Loc} {n : ℤ} :
    ⊢ {{l ↦ᵥ .int n}}
        [e| ~incr ~l; !~l]
      {{r. ⌜r = .int (n + 1)⌝ ∗ l ↦ᵥ .int (n + 1)}} := by
  hoare_step incr_spec
  hoare_steps
  hoare_step
  xsimpl

/-!
Tagging the specification makes this automatic.
-/

attribute [hoare_spec] incr_spec

example {l : Loc} {n : ℤ} :
    ⊢ {{l ↦ᵥ .int n}}
        [e| ~incr ~l; ~incr ~l; !~l]
      {{r. ⌜r = .int (n + 1 + 1)⌝ ∗ l ↦ᵥ .int (n + 1 + 1)}} := by
  hoare_steps
  hoare_step
  xsimpl

/-!
Non-recursive functions with no specification are unfolded, by both {tactic}`hoare_step` and {tactic}`hoare_steps`.

Recursive functions should be handled using {tactic}`hoare_loeb`.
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

{tactic}`hoare_norm` normalises the precondition.
It will introduce existentials and pure facts, distribute laters, etc.

The other tactics call it automatically, so it only has to be written by hand in these situations:

- to name what it introduces
- after using other tactics, like {tactic}`grw` or {tactic}`unfold f`
-/

example {l : Loc} :
    ⊢ {{∃ₛ n : ℤ, l ↦ᵥ .int n ∗ ⌜0 ≤ n⌝}}
        [e| !~l]
      {{r. ∃ₛ n : ℤ, ⌜r = .int n ∧ 0 ≤ n⌝}} := by
  hoare_norm with n hn
  hoare_step
  hoare_step
  grw [← HPred.ex_intro n]
  xsimpl
  exact ⟨rfl, hn⟩

/-!
Laters are dropped from timeless assertions, like points-to.
-/

example {l : Loc} {v : Val} :
    ⊢ {{▷ (l ↦ᵥ v)}}
        [e| !~l]
      {{r. ⌜r = v⌝}} := by
  hoare_norm
  hoare_step
  hoare_step
  xsimpl

/-!
Updates in the precondition are dropped.
-/

example {l : Loc} {P Q : HPred M} (h : P ⊢ |==> Q) :
    ⊢ {{P ∗ l ↦ᵥ .int 0}} [e| !~l] {{_r. Q}} := by
  grw [h]; hoare_norm
  hoare_step
  hoare_step
  xsimpl

/-!
## Ghost updates

{tactic}`hoare_upd h` takes a lemma {lit}`h` of the form {lit}`P ⊢ Q`, {lit}`P ⊢ |==> Q` or {lit}`P ⊢ |={E}=> Q`, where {lit}`E` is the mask of the goal.
It finds the left-hand side of {lit}`h` in the precondition (modulo AC of ∗, unlike {tactic}`grw`'s syntactic matching), and replaces it with
the right-hand side.
It also normalises, eliminating the update.

The tradeoffs with {tactic}`grw [h]` are: {tactic}`grw` works not just at the top level but at any monotone position, and in the postcondition (←) as well.
-/

/-- Example lemma which allocates an invariant. -/
theorem inv_alloc {P : HPred M} {E : Mask} :
    P ⊢ |={E}=> (∃ₛ ι, inv ι P) := by
  grw [HPred.later_intro (P := P)]
  apply ownInv_alloc

example :
    ⊢ {{(emp : HPred M)}}
        [e| ref 0]
      {{r. ∃ₛ l, ⌜r = .loc l⌝ ∗ ∃ₛ ι, inv ι (l ↦ᵥ .int 0)}} := by
  hoare_step with l
  -- here we leave P implicit, since it's the whole precondition,
  -- but we may have to specify a part of it explicitly
  hoare_upd inv_alloc with ι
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

{tactic}`hoare_cases` splits the first disjunction in the precondition, producing two goals.
-/

example {l : Loc} :
    ⊢ {{l ↦ᵥ .int 0 ∨ₕ l ↦ᵥ .int 1}}
        [e| !~l]
      {{r. ⌜r = .int 0 ∨ r = .int 1⌝}} := by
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

{tactic}`hoare_inv ι` opens the invariant {lit}`inv ι I` around the next instruction, which must be atomic.

{lit}`I` is added to the precondition. The {lit}`inv` assertion stays.
The postcondition becomes {lit}`I`, along with a {lit}`wp` goal for the continuation.
-/

/--
trace: case hcont.hcont.hcont.hcont.hcont
M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : StdRA M
l ι : Loc
n : ℤ
hn : 0 ≤ n
⊢ PRE l ↦ᵥ ↑n ∗ inv ι (∃ₛ n, l ↦ᵥ ↑n ∗ ⌜0 ≤ n⌝)
    POST v. (∃ₛ n, l ↦ᵥ ↑n ∗ ⌜0 ≤ n⌝) ∗ wp true ⊤ [e| let x = ~v in x + 1] fun r => ∃ₛ k, ⌜r = ↑k ∧ 1 ≤ k⌝
    MASK ⊤ \ {ι}
    CODE [e| !~l]
-/
#guard_msgs in
example {l ι : Loc} :
    ⊢ {{inv ι (∃ₛ n : ℤ, l ↦ᵥ .int n ∗ ⌜0 ≤ n⌝)}}
        [e| let x = !~l in x + 1]
      {{r. ∃ₛ k : ℤ, ⌜r = .int k ∧ 1 ≤ k⌝}} := by
  -- 0. Open the invariant.
  hoare_inv ι with n hn
  trace_state
  -- 1. Step the atomic instruction
  hoare_step
  -- 2. Make {lit}`I` hold again (here, nothing has to be done)
  -- 3. Close invariant and resume the program
  hoare_step
  hoare_steps
  hoare_step
  grw [← HPred.ex_intro (n + 1)]
  xsimpl
  exact ⟨rfl, by omega⟩

example {l ι : Loc} :
    ⊢ {{inv ι (∃ₛ n : ℤ, l ↦ᵥ .int n ∗ ⌜0 ≤ n⌝)}}
        [e| FAA(~l, 1)]
      {{_r. emp}} := by
  hoare_inv ι with n hn
  hoare_step
  hoare_step
  xsimpl
  omega

/-!
## Recursion

{tactic}`hoare_loeb` applies Löb induction.
-/

/-
The function below reads a location until it is nonzero.
Note that there is no decreasing argument.
We are doing induction on the step index.
-/
def wait : Val :=
  [v| rec wait l -> let x = !l in ifz x then wait l else ()]

/--
trace: case hcont
M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : StdRA M
l : Loc
n : ℤ
x✝ : Unit
⊢ PRE (∀ₛ y, {{l ↦ᵥ ↑n}} [e| ~wait ~l] {{_r. l ↦ᵥ ↑n}}) ∗ l ↦ᵥ ↑n
    POST _r. l ↦ᵥ ↑n
    CODE [e| let x = !~l in ifz x then ~wait ~l else ()]
-/
#guard_msgs in
example {l : Loc} {n : ℤ} :
    ⊢ {{l ↦ᵥ .int n}} [e| ~wait ~l] {{_r. l ↦ᵥ .int n}} := by
  hoare_loeb
  hoare_step -- unfolds wait only in the program
  trace_state
  hoare_step
  by_cases hn : n = 0
  · subst hn
    hoare_steps
    hoare_step
    xsimpl
  · hoare_steps -- applies the induction hypothesis
    hoare_step
    xsimpl

/-!
When the recursive call changes an argument, the induction hypothesis must hold for every value of it.
{tactic}`hoare_loeb generalizing m` quantifies the hypothesis over {lit}`m`.
-/

def countdown : Val :=
  [v| rec go n -> ifz n then () else go (n + -1)]

example {m : ℤ} {R : HPred M} :
    ⊢ {{R}} [e| ~countdown ~m] {{_r. R}} := by
  hoare_loeb generalizing m
  hoare_steps
  -- stepping past the conditional requires a hypothesis about m
  by_cases hm : m = 0
  · subst hm
    hoare_steps
    hoare_step
    xsimpl
  · hoare_steps
    hoare_step
    xsimpl

/-!
## HPred Entailments

When the program has finished, the goal is an entailment.
A number of introduction rules used as backward rewrites are useful to manipulate the postcondition before giving it the whole thing to {tactic}`xsimpl`.

* {name}`fupd_intro` drops an update.
* {name}`HPred.or_intro_l` and {name}`HPred.or_intro_r` choose a disjunct.
* {name}`HPred.later_intro` drops a later.
* {name}`HPred.ex_intro` chooses a witness.
-/

example {l : Loc} {R : HPred M} :
    l ↦ᵥ .int 1 ∗ R ⊢ |={⊤}=> ((l ↦ᵥ .int 0 ∗ R ∨ₕ l ↦ᵥ .int 1) ∗ ▷ R) := by
  grw [← fupd_intro, ← HPred.or_intro_r, ← HPred.later_intro]

/-!
## Miscellaneous

- Use {tactic}`grw [ownInv_dup]` to duplicate persistent hypotheses
- {lit}`fork` is not automated. Split the precondition and apply {name}`hoare_fork_bind`.
- Normalisation may simplify the postcondition, for example turning a trivial equation into {lit}`True`.
-/

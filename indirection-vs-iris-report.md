# Indirection theory vs. the COFE solver and Iris: session report

2026-12-29

This report covers one working session on the `indirection` repository. It added three directories of Lean under `Indirection/Indirection/Theory/` and one under `ProgramLogic/`, all aimed at one question: how does building a step-indexed separation logic on indirection theory compare, in size and in structure, with building it the Iris way?

The comparison runs on two fronts, plus a canonicity result that ties the first front together:

- **Front 1** compares the two ways of solving the recursive domain equation: the knot construction against a COFE solver.
- **Canonicity** proves that the indirection-theory axioms have exactly one model up to a unique isomorphism, and uses this to show that the COFE solver's solution is the knot.
- **Front 2** compares the base logic built on each model, rule for rule, and then two resource-algebra instances.

Everything described here builds. Nothing is committed.

## Summary of findings

| Question | Indirection | Iris-style | Verdict |
|---|---|---|---|
| Solving the domain equation (front 1) | 141 | 292 | Knot is half the size |
| Base logic, total (front 2) | 1794 | 1416 | Iris about 20% shorter |
| Base logic, rules only | about equal | about equal | No difference |
| Agreement instance | 105 | 175 | Indirection 40% shorter |
| Auth instance | 100 | 167 | Indirection 40% shorter |
| Auth prerequisites (`Option`, `Ex`, `LocalUpdate`) | 174 | 313 | Indirection 45% shorter |

All figures are code lines: blank lines, comments and docstrings are excluded.

In words:

1. The knot construction is about half the size of a COFE solver plus the functor needed to instantiate it.
2. Once proof style is held equal, the logical rules cost the same on both models. The Iris base logic is shorter overall because the indirection side carries model plumbing that Iris does not need: joins of worlds commuting with aging, the core lifted to worlds, and coherent families of resources.
3. Resource-algebra instances cost 40 to 45% less on the indirection side. Every extra line on the Iris side is a step-indexing obligation: a distance on the carrier, non-expansiveness of each operation, and the extension axiom.

So the base logic is not shorter over indirection theory. The measurable advantage is in constructing the domain and in defining resource algebras. Because instances are written many times and the base logic once, the second of these is the one that compounds.

## What was built

| Directory | Purpose | Files | Raw lines | Code lines |
|---|---|---|---|---|
| `Indirection/Indirection/Theory/CofeSolver/` | Front 1: COFE solver and its model | 4 | 429 | 342 |
| `Indirection/Indirection/Theory/Canonicity/` | Canonicity of the knot | 4 | 253 | 201 |
| `Indirection/Indirection/Theory/IrisBase/` | Front 2: Iris-style base logic | 10 | 1781 | 1416 |
| `ProgramLogic/Indirection/ProgramLogic/IrisRA/` | Front 2: two CMRA instances and prerequisites | 5 | 763 | 655 |

`Indirection/Indirection/Theory.lean` was edited to import the first three directories.

**Verification.**

- `lake build` in the `Indirection` package succeeds.
- An audit of all 711 declarations in the namespaces `Indirection.Cofe`, `Indirection.Iris` and `Indirection.KnotModel` found no axioms beyond `propext` and `Quot.sound`, and no `sorry`.
- The five `IrisRA` files build in the `ProgramLogic` package. The agreement instance additionally uses `Classical.choice`, through Mathlib's set library.
- A scratch check instantiated `UCMRA` at `Unit` and `URFunctor` at a constant functor, to confirm the classes are satisfiable and that `IProp` is non-trivial. This check is not in the repository.
- Not re-run: the full `ProgramLogic` build and the `Examples` build. Nothing in them imports the new files.

**How the work was done.** Claude worked out the designs in the main session and delegated most of the Lean to subagents, one file each. Their output was then checked by building and by the axiom audit.

## Front 1: solving the domain equation

### The task

The starting point was the blog post "COFE solver" by Viet Anh Nguyen, a didactic Rocq version of Iris's solver. It finds a type `T` with `T ≅ F T T` for a locally contractive bifunctor `F`. The post leaves `dist`, `F`, `dimap`, their laws, an inhabitant and completeness-preservation as parameters and axioms. The task was to port it to Lean, replace the axioms with a real model in the most minimal way, and reach the same place as the knot.

### What is in `CofeSolver/`

| File | Code lines | Contents |
|---|---|---|
| `OFE.lean` | 68 | `OFE` (a step-indexed distance whose limit is equality), `Chain`, `COFE`, bundled non-expansive maps, bundled objects `COFEObj`, and the functor interface `OFunctor` |
| `Solver.lean` | 169 | `approx`, `shift`, `Tower`, `embed`, `proj`, `roll`, `unroll`, and the isomorphism `unroll_roll`, `roll_unroll` |
| `Model.lean` | 55 | The concrete functor `predFunctor G` |
| `Knot.lean` | 50 | The solution satisfies the indirection axioms and is isomorphic to `Knot M` |

### The main result

For any `F : OFunctor`:

```lean
def roll   : F.obj (towerObj F) (towerObj F) -n> towerObj F
def unroll : towerObj F -n> F.obj (towerObj F) (towerObj F)
theorem unroll_roll (x) : unroll F (roll F x) = x
theorem roll_unroll (t) : roll F (unroll F t) = t
```

Both maps are non-expansive, and the round trips are Leibniz equalities.

### Where the port departs from the post

**No axioms.** The post's parameters became a typeclass (`OFE`) and a structure (`OFunctor`). The post's `dimap` acts on arbitrary functions, which has no real model; here it acts on bundled non-expansive maps. The post's separate assumption that `F` preserves completeness disappears because `OFunctor.obj` maps complete objects to complete objects.

**No casts.** The post defines `up`, `down`, their iterates, a `cast` along equalities of naturals, and then `shift m n` by case analysis. Its key lemma, `dimap_shift_shift`, says that `dimap (shift m n) (shift n m)` is approximately `shift (S n) (S m)`. This port takes that lemma as the definition:

```lean
def shift : (m n : Nat) → (approx F m -n> approx F n)
  | _, 0 => Hom.const ()
  | 0, n + 1 => Hom.const (F.map (shift n 0) (shift 0 n) F.inhabitant)
  | m + 1, n + 1 => F.map (shift n m) (shift m n)
```

`up`, `down`, the iterates and `cast` are gone. A single lemma covers every composition fact the construction needs:

```lean
theorem shift_shift (b : Nat) : ∀ (a c n : Nat) (x : approx F a),
    n < b ∨ a ≤ b ∨ c ≤ b →
    shift F b c (shift F a b x) ≡{n}≡ shift F a c x
```

Going through level `b` is exact when `b` is at least one of the endpoints, and accurate to every level below `b` otherwise. This makes the Lean solver shorter than a literal port would be, which is deliberate: it gives the COFE side its best case.

### The model

`predFunctor G` works for any lawful covariant functor `G : Type → Type`, the same input the indirection axioms take. For an OFE `α`:

- `Trunc n α` is `α` quotiented by "agree at every level below `n`".
- `World G α := Σ n, G (Trunc n α)`.
- `Pred G α := World G α → Prop`, with two predicates at distance `n` when they agree on worlds of level at most `n`.
- `predFunctor G` sends `A` to `Pred G A`, acting contravariantly through `Trunc.map`.

Its solution `T` satisfies `T ≅ (World G T → Prop)`. The step-indexed structure on `G`'s argument is induced by the quotient, so no CMRA layer is needed for front 1.

### The comparison

| | Raw | Code |
|---|---|---|
| `Base/Knot.lean`, lines 1–197 (`RawPredAt`, `Knot`, `stratify`, `unstratify`, round trips, `approx`) | 197 | 141 |
| `OFE.lean` + `Solver.lean` + `Model.lean` | 363 | 292 |
| of which the generic solver (`OFE.lean` + `Solver.lean`) | 289 | 237 |

Reaching the squash/unsquash interface costs about 45 more code lines on the knot side (`knotModel` in `Canonicity/Knot.lean`) and 50 on the COFE side (`CofeSolver/Knot.lean`).

The solver is more general than the knot: it handles any locally contractive mixed-variance functor, where the knot handles the one shape `K ≅ ℕ × G (K → Prop)`. The comparison is about what it costs to get that one shape.

## Canonicity: what exactly is proved

### The axioms

`Canonicity/Axioms.lean` states the indirection-theory axioms for any `F : Type → Type` with a `Functor` instance:

```lean
structure KnotModel (F : Type → Type) [Functor F] where
  K : Type
  squash : Nat × F (K → Prop) → K
  unsquash : K → Nat × F (K → Prop)
  squash_unsquash : ∀ k, squash (unsquash k) = k
  unsquash_squash : ∀ n x,
    unsquash (squash (n, x)) = (n, (fun p k => (unsquash k).1 < n ∧ p k) <$> x)
```

From a model one defines `level k := (unsquash k).1`, `approx n p := fun k => level k < n ∧ p k`, and

```lean
def age1 (A : KnotModel F) (k : A.K) : Option A.K :=
  match A.unsquash k with
  | (0, _) => none
  | (n + 1, x) => some (A.squash (n, x))
```

Predicates are `K → Prop`. The Rocq signature `KNOT` in `msl/knot.v` is slightly more general in its predicate type (`knot * other -> T` with a bottom element) and takes level and aging as part of the signature with axioms tying them to `unsquash`. Here they are derived.

### Theorem 1: any two models are isomorphic

```lean
structure Iso (A B : KnotModel F) where
  f : A.K → B.K
  g : B.K → A.K
  g_f : ∀ k, g (f k) = k
  f_g : ∀ k, f (g k) = k
  f_unsquash : ∀ k, B.unsquash (f k) = ((A.unsquash k).1, (· ∘ g) <$> (A.unsquash k).2)
  g_unsquash : ∀ k, A.unsquash (g k) = ((B.unsquash k).1, (· ∘ f) <$> (B.unsquash k).2)
  f_squash : ∀ n x, f (A.squash (n, x)) = B.squash (n, (· ∘ g) <$> x)
  g_squash : ∀ n x, g (B.squash (n, x)) = A.squash (n, (· ∘ f) <$> x)

def iso (A B : KnotModel F) : Iso A B      -- requires [LawfulFunctor F]
```

This is the content of `Unique_Knot` in `msl/knot_unique.v`: the `Iso` structure matches its `ISOMORPHIC_KNOTS` signature field for field.

The proof is 84 code lines against roughly 1000 lines of Rocq. The Rocq proof iterates a pair of functions through stages and proves stability between stages. Here the map is defined in one step by well-founded recursion on the level, with the two models swapped in the recursive call:

```lean
def fwd (A B : KnotModel F) (k : A.K) : B.K :=
  B.squash (A.level k,
    (fun p k2 => ∃ _ : B.level k2 < A.level k, p (fwd B A k2)) <$> (A.unsquash k).2)
termination_by A.level k
```

The bound inside the predicate is what makes the recursion terminate; a congruence lemma then removes it, giving the equation `fwd A B k = B.squash (level k, (· ∘ fwd B A) <$> (unsquash k).2)`. Everything else follows from that equation. Because the statement is symmetric in the two models, each fact is proved once and used in both directions.

### Theorem 2: the isomorphism is unique

This goes beyond the Rocq development, which proves existence only.

```lean
theorem Iso.f_eq_fwd (i : Iso A B) (k : A.K) : i.f k = fwd A B k
theorem Iso.unique (i1 i2 : Iso A B) : i1 = i2
```

Every isomorphism of knot models is the canonical one. Together with Theorem 1, there is exactly one isomorphism between any two models.

### Theorem 3: the isomorphism commutes with aging

```lean
theorem Iso.age1 (i : Iso A B) (k : A.K) : (A.age1 k).map i.f = B.age1 (i.f k)
```

Level preservation is immediate from `f_unsquash`.

### Theorem 4: the repository's knot is a model

```lean
def knotModel (M) [∀ P, URA (M P)] [RAFunctor M] : KnotModel (Res M)
theorem knotModel_age1 (k : Knot M) : (knotModel M).age1 k = age1 k
def knot_canonical (A : KnotModel (Res M)) : KnotModel.Iso A (knotModel M)
```

`knotModel` takes `K := Knot M`, builds `squash` from `stratify` and `unsquash` from `unstratify`. Its level is the knot's level by `rfl`, and `knotModel_age1` shows its derived aging is the aging defined in `Base/Knot.lean`. So the model structure carries the same level and aging the base logic uses.

### Theorem 5: the COFE solver's solution is the knot

```lean
def towerModel (G) [Functor G] [LawfulFunctor G] : KnotModel G
def towerModel_canonical (M) [∀ P, URA (M P)] [RAFunctor M] :
    KnotModel.Iso (Cofe.towerModel (Res M)) (knotModel M)
```

`towerModel` takes `K := World G T` where `T` is the solver's solution for `predFunctor G`. Its `squash` and `unsquash` are built from a `stratify` (the quotient map after `roll`) and an `unstratify` (cut the predicate off at level `n`, after `unroll`), with the same two round-trip lemmas the knot has. `towerModel_canonical` is then one line, by Theorem 1.

This is the precise sense in which front 1 "reaches the same place": instantiated at the knot's equation, the solver produces a model of the indirection axioms, and that model is isomorphic to `Knot M` by a unique isomorphism that preserves level and aging.

### What is not proved

- **No transport of the base logic.** `Base/` is written against the concrete `Knot M`, not against `KnotModel`. No theorem carries `HPred`, `∗`, `▷` and the rest across an isomorphism. The isomorphism makes this possible in principle; it is not done.
- **No hereditary variant.** The axioms quantify over arbitrary predicates `K → Prop`, matching `msl/knot.v`. There is no counterpart of `msl/knot_hered.v`, where predicates are hereditary.
- **Nothing about other functors.** `towerModel_canonical` concerns `predFunctor` only. It is not an equivalence between the two methods.

### Relation to the guppy tower

The "guppy" approximation tower is in `ProgramLogic/Test/ApproxTower.lean` (63 code lines), in the namespace `ApproxTower`. It is not in `Theory/`, and nothing else in the repository refers to it.

**What it is.** A sequence of stages, each a carrier type with a well-formedness predicate:

- Stage 0 is `PUnit`.
- Stage `n + 1` consists of pairs `(prev, hprop)` where `prev` is an element of stage `n` and `hprop` is a predicate on `GHeap M` of stage `n`, subject to a consistency condition: whenever `hprop` holds of a resource, `prev`'s predicate holds of that resource aged one step.

So each stage holds stratified predicates that are closed under aging, and whose nested predicates are closed under aging too.

**What is proved about it.** The file defines `toPredAt n : carrier n → RawPredAt M n`, an embedding into the knot's stratified predicates, and proves `toPredAt_consistent`: the image satisfies `Consistent`, the statement that each layer of a `RawPredAt` implies the layer below it under aging. It does not prove that `toPredAt` is injective or that it hits every consistent element.

**How it relates to this session's work.**

- *Structurally*, the guppy tower is the same kind of object as the solver's `approx` tower in front 1: stage `n + 1` is "predicates over resources of stage `n`", and coherence between adjacent stages is required. The difference is where coherence is imposed. The guppy tower imposes it inside each stage, as a subtype. The solver imposes it only at the limit, in the `down` field of `Tower`. The knot's `RawPredAt` imposes none and keeps every layer as a plain product.
- *Formally, no theorem from this session connects the two.* The canonicity theorem does not apply to the guppy tower as it stands. A knot built from guppy stages would hold only age-consistent predicates, so it could not satisfy `unsquash (squash (n, x)) = (n, approx n <$> x)` for an arbitrary `x : F (K → Prop)`. It would be a model of the hereditary axioms, for which canonicity is not proved here.

**The missing theorem.** To relate them one would state a hereditary variant of `KnotModel` (predicates restricted to those closed under aging), show the guppy tower yields a model of it, show the knot with `HPred` yields another, and prove canonicity for that variant. The proof technique of Theorem 1 should carry over, since it only uses the two round-trip axioms and induction on the level, but this has not been attempted.

## Front 2: the base logic

### Setup

`IrisBase/` is a self-contained Iris-style base logic. It has its own copies of the OFE and solver files, so front 1 is untouched.

Three decisions shaped it, each made during the session:

1. **Follow iris-lean's current encoding.** The local iris-lean checkout retired setoid equality in July 2026. Its OFE axiom is `x = y ↔ ∀ n, x ≡{n}≡ y`, and its `UPred` takes its resource from a subtype `ValidAt M n` of resources valid at `n`, so that predicates agreeing on valid resources are equal. `IrisBase` does the same.
2. **Do not port iris-lean's generalisations.** It uses plain CMRAs and `Nat` step indices, not iris-lean's ordered resource algebras or abstract step-index types, since indirection theory has neither.
3. **Mirror `Base/` declaration by declaration.** Each Iris file was written against its `Base/` counterpart: same declaration order and names, statements copied verbatim up to `HPred` → `UPred`, and the same kind of proof for each rule (semantic where `Base/` unfolds the model, derived where `Base/` derives). The aim is that every difference in size is caused by the model.

### Contents

| File | Code lines | Contents |
|---|---|---|
| `OFE.lean`, `Solver.lean` | 68, 169 | Copies of front 1 |
| `CMRA.lean` | 147 | `CMRA`, `UCMRA` with step-indexed validity and the extension axiom; inclusion; the core; frame-preserving updates |
| `UPred.lean` | 74 | `ValidAt`, `UPred`, its OFE and COFE instances, entailment |
| `Logic.lean` | 282 | Pure, `∧`, `∨`, `→`, `∀`, `∃`, `▷`, Löb, except-0, timelessness |
| `Separation.lean` | 329 | `∗`, `-∗`, `|==>`, `□`, `Persistent`, iterated `∗` |
| `Own.lean` | 71 | `Own`, `Valid` and their rules |
| `Rec.lean` | 100 | Function-space COFE, Banach fixed point, `fixpoint_unfold`, `fixpoint_ind`, `fixpoint_mono` |
| `Agree.lean` | 108 | Non-expansiveness of every connective, internal equality |
| `IProp.lean` | 68 | `URFunctor`, `upredFunctor`, `IProp` with `fold`/`unfold` |

`IProp R` is `UPred (R.obj (IPre R) (IPre R))`, where `IPre R` is the solver's solution for `upredFunctor R`, as in Iris.

### The comparison

| Layer | Indirection | Code | Iris | Code |
|---|---|---|---|---|
| Algebra | `Rel` + `RA` | 207 | `OFE` + `CMRA` | 215 |
| Domain and predicate type | `Knot`, lines 1–427 | 312 | `Solver` + `IProp` + `UPred` | 311 |
| Non-separating logic | `Knot`, lines 428–890 | 336 | `Logic` | 282 |
| Fixed points | `Rec` | 116 | `Rec` | 100 |
| Separation, wand, update, persistence | `Separation` | 562 | `Separation` | 329 |
| Ownership | `Own` | 137 | `Own` | 71 |
| Internal equality | `Agree` | 124 | `Agree` | 108 |
| **Total** | | **1794** | | **1416** |

As a formatting-insensitive cross-check, non-whitespace characters are 54,978 against 41,875: the same direction and nearly the same ratio.

### Where the difference comes from

**The rules are the same size.** In `Logic.lean` most rules are line-for-line identical to `Base/Knot.lean`. In `Separation.lean` the shared rules come to about 300 lines against about 308.

**The gap is model plumbing on the indirection side.**

| Indirection-only machinery | Code lines |
|---|---|
| Joins of knots and their commutation with aging and extension (`Knot.Join`, `JoinCommut`, `age_op`, `age_op_inv`, …) | 97 |
| `intro`/`elim` wrappers for `∗`, `-∗`, `|==>`, which are identities on the Iris side | 58 |
| The core lifted to worlds and its commutation lemmas (`coreW`, `age_coreW`, `coreW_laterR`, …) | 48 |
| Coherent families and two hereditariness proofs in `Own` | 44 |
| The `Modality`/`box` layer | 39 |
| `Knot.Join.rExt_left` | 11 |

The common cause is that an indirection-theory world bundles a level with a resource stratified at that level. Aging changes the resource, so every operation on resources has to be shown to commute with aging. In Iris the step index and the resource are independent, and there is nothing to commute.

**Individual rules that differ.**

- Iris longer: `later` written out with its monotonicity proof (4 against 1), `impl` (4 against 3), `later_sepConj_mp` (16 against 14), `wand_elim_r` (5 against 3).
- Iris shorter: `goedel_loeb` (6 against 12, since induction is directly on the step index), `bupd_frame_l` (10 against 16), `persistently_later` (3 against 4), and several later and timelessness proofs by one line each.

**Fixed points.** `fixpoint` is 2 lines against 10 and the iteration is 18 against 30, but the Iris side pays 11 lines for function-space instances and its limit comes from the `COFE (UPred M)` instance, counted under `UPred`.

**The domain layer is a wash** (312 against 311), even with the cast-free solver.

### Statements that differ in content

- `bupd_extract_level` has no knot to quantify over.
- `Coherent`, its closure lemmas and `Own_congr` have no Iris counterpart, since one owns a single element.
- `fixpoint_ind`'s two side conditions change from agreement at levels to `W1 ≡{n}≡ W2`.
- `later_sepConj_mp` uses the plain CMRA extension axiom; iris-lean uses an ordered-RA lemma that does not exist here.

## Front 2, continued: two resource-algebra instances

The base-logic comparison leaves out the cost of instantiating the logic. To measure it, two algebras from `ProgramLogic/Indirection/ProgramLogic/RA/` were ported to CMRAs in `ProgramLogic/Indirection/ProgramLogic/IrisRA/`, each mirroring its template declaration by declaration.

| Algebra | Indirection (`RA/`) | Iris (`IrisRA/`) | Ratio |
|---|---|---|---|
| Agreement (`Ag`) | 105 | 175 | 1.67 |
| Auth | 100 | 167 | 1.67 |
| `Option` (prerequisite) | 119 | 211 | 1.77 |
| `Ex` (prerequisite) | 37 | 84 | 2.27 |
| `LocalUpdate` (prerequisite) | 18 | 18 | 1.00 |
| **Total** | **379** | **655** | **1.73** |

### Where the Iris lines go

In every file the mirrored content (definitions, the fields `RA` and `CMRA` share, the derived lemmas) is the same size on both sides. The extra lines are obligations the indirection side does not have:

| Obligation | `Ag` | `Option` | `Ex` | `Auth` |
|---|---|---|---|---|
| A distance on the carrier and its OFE instance | 60 | 35 | 32 | 8 |
| `op_ne`, `pcore_ne`, `validN_ne` | 18 | 36 | 8 | 31 |
| Extension axiom | 11 | 15 | 4 | 12 |
| Index monotonicity and `valid_iff_validN` | 3 | 12 | 3 | 10 |
| Non-expansiveness of the map | 10 | – | – | – |

For agreement, the Iris carrier also has to be finite non-empty sets, because showing that sets equal at every level are equal needs a pigeonhole argument. The indirection side uses arbitrary non-empty sets.

### Why the gap is understated

- **Agreement's validity.** The Iris port defines validity as pairwise agreement, where the template uses "is a singleton". That saved about 13 lines on the Iris side for reasons unrelated to the model. With the same definition on both sides the gap would be wider.
- **No functor instance.** The template ends with an `RAFunctor` instance (8 lines, plus a 14-line `map_split`). The Iris port has no counterpart, because `IrisBase` only has a unital functor and agreement is not unital. A faithful one would also need a "later" construction to make the functor contractive.
- **`pcore_mono` is stated differently** in `RA` and `CMRA`, which favours the Iris side by a few lines in `Option`.

### What this does not measure

The auth port is the plain authoritative algebra, matching the template. It is not iris-lean's view-based auth with fractions.

## Threats to validity

- **The solver is not Iris's.** `IrisBase/Solver.lean` is the cast-free solver from front 1. A literal port of Iris's would be longer, so the 311 for the domain layer is a lower bound for Iris.
- **`Base/` was not restyled.** Only the Iris side was written to match. Some indirection-only plumbing, such as the 58 lines of `intro`/`elim` wrappers, comes from worlds being a subtype with validity proofs and might shrink under a different encoding.
- **Library factoring.** A few differences are not the model and roughly cancel: `Own_combine` composes a one-sided lemma twice where `Base/` has a two-sided one; `Own_core` uses a core lemma that `Base/` derives inline.
- **Line counts are a coarse measure.** They do not capture conceptual prerequisites. The indirection side needs no OFEs, chains, limits or Banach; the table counts those lines but not what it costs a reader to learn them.
- **Leibniz equality.** Both sides use plain equality. Rocq Iris uses setoids and would need rewriting infrastructure on top; that cost does not appear because the comparison follows iris-lean.

## Things to review

- **Mathlib imports in `IrisRA/Ag.lean`.** Two are public: `Mathlib.Basic.Finite.Defs` (forced by `Set.Finite` in the definition of `Ag`) and `Mathlib.Data.Set.Image` (forced by `Set.Nonempty.image` in the body of `map`). `Mathlib.Data.Set.Finite.Basic` is a plain import. The other four `IrisRA` files import no Mathlib.
- **`IrisRA/` is not imported by `ProgramLogic.lean`**, so the default `ProgramLogic` build does not cover it. Build it with `lake build Indirection.ProgramLogic.IrisRA.Ag Indirection.ProgramLogic.IrisRA.Auth`.
- **Module visibility.** The new files use `@[expose] public section` and `public import`. `@[expose]` is required: without it `approx F 0` does not unfold to `Unit`. No attempt was made to demote individual `public import`s.
- **Formatting.** `CofeSolver/` and `Canonicity/` follow the style guide. `IrisBase/` and `IrisRA/` copy the statement layout of their `Base/` and `RA/` counterparts, so they depart from the one-hypothesis-per-line rule wherever the originals do.
- **New global instances.** `Functor (Res M)` and `LawfulFunctor (Res M)` in `Canonicity/Knot.lean`. All notations in `IrisBase/` are scoped to `Indirection.Iris`.
- **A finding in `Base/`.** `Indirection.fixpoint_unfold` in `Base/Rec.lean` depends on `Classical.choice`. An agent traced this to a bare `omega` on a non-arithmetic goal but did not confirm it is the only cause. `Base/` was not changed.

## Possible next steps

1. A hereditary variant of `KnotModel` with its own canonicity proof, which is what a formal link to the guppy tower needs.
2. Restate `Base/` against `KnotModel`, so the base logic applies to any model, including the solver's.
3. Restyle `Base/` to remove plumbing that is an artefact of the encoding, then recount front 2.
4. A non-unital functor class and a "later" construction in `IrisBase`, so the agreement comparison can include the functor instance.

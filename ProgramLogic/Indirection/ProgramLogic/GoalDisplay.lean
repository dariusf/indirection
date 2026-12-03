import Lean
import Indirection.Base.Separation

/-! # Block display for triple goals

Pretty-prints a goal `ctx ⊢ triple ...`.

Register a triple with `declare_goal_display`, mapping labels to the parameter names of its definition.

```
declare_goal_display Indirection.Hazel.hoare where
  PRE := P
  POST := Q
  PROTO := Ψ hide Indirection.Hazel.bot
  MULTI := ms hide Bool.false
  MASK := E hide Top.top
  CODE := e
```

- Lines are shown in the order given, with `CODE` always last. Exactly one `CODE` is required.
- `hide c` omits the line when the argument's head constant is `c`.
- `CTX` is the left side of `⊢` and is added automatically.

`set_option pp.goal.block false` disables this. -/

namespace Indirection.GoalDisplay

open Lean Elab Command Meta PrettyPrinter Delaborator SubExpr

register_option pp.goal.block : Bool := {
  defValue := true
  descr := "display a triple goal as a block of labelled lines"
}

inductive Kind where
  | plain
  | conj
  | post
  | code
  deriving Inhabited, BEq

structure Field where
  label : String
  idx : Nat
  hide : Option Name
  kind : Kind
  deriving Inhabited

structure Spec where
  head : Name
  arity : Nat
  fields : Array Field
  deriving Inhabited

initialize displayExt : SimplePersistentEnvExtension Spec (NameMap Spec) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m s => m.insert s.head s
    addImportedFn := fun ss => ss.foldl (fun m a => a.foldl (fun m s => m.insert s.head s) m) {}
  }

syntax goalLineTerm := ident ppHardSpace term
syntax goalLinePost := ident ppHardSpace ident ". " term
syntax goalLineConjFirst := ident ppHardSpace
  ppRealGroup(ppIndent(sepBy1(term, " ∗", " ∗" ppSpace)))
syntax goalLineConj := ident ppHardSpace
  ppRealGroup(ppIndent(ppIndent(sepBy1(term, " ∗", " ∗" ppSpace))))
syntax goalLine := goalLineTerm <|> goalLinePost <|> goalLineConjFirst <|> goalLineConj

syntax goalBlock := goalLine (ppLine goalLine)*

syntax goalField := ident " := " ident (&" hide " ident)?

syntax "declare_goal_display " ident " where" (ppLine goalField)+ : command

def kindOf : String → Kind
  | "PRE" => .conj
  | "POST" => .post
  | "CODE" => .code
  | _ => .plain

elab_rules : command
  | `(declare_goal_display $head where $fs*) => do
    let head ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo head
    let names ← liftTermElabM do
      forallTelescope (← getConstInfo head).type fun xs _ => xs.mapM fun x => x.fvarId!.getUserName
    let mut fields : Array Field := #[]
    for f in fs do
      let label : Ident := ⟨f.raw[0]⟩
      let param : Ident := ⟨f.raw[2]⟩
      let hide : Option Ident := if f.raw[3].getNumArgs == 2 then some ⟨f.raw[3][1]⟩ else none
      let some idx := names.idxOf? param.getId
        | throwErrorAt param "{head} has no parameter named {param.getId}"
      let hide ← hide.mapM fun h => liftCoreM <| realizeGlobalConstNoOverloadWithInfo h
      let label := label.getId.toString
      fields := fields.push { label, idx, hide, kind := kindOf label }
    let code := fields.filter (·.kind == .code)
    unless code.size == 1 do throwError "expected exactly one CODE field"
    fields := fields.filter (·.kind != .code) ++ code
    modifyEnv (displayExt.addEntry · { head, arity := names.size, fields })

partial def conjuncts (t : Term) : Array Term :=
  match t with
  | `($a ∗ $b) => #[a] ++ conjuncts b
  | _ => #[t]

def delabConjs : DelabM (Array Term) := do
  return conjuncts ⟨← liftM (parenthesizeTerm (← delab))⟩

def delabLine (label : Ident) (kind : Kind) (first : Bool) : DelabM (TSyntax ``goalLine) := do
  let line : Syntax ← match kind with
    | .conj => do
      let cs : Syntax.TSepArray `term "∗" := .ofElems (← delabConjs)
      if first then pure (← `(goalLineConjFirst| $label:ident $cs∗*)).raw
      else pure (← `(goalLineConj| $label:ident $cs∗*)).raw
    | .post =>
      if (← getExpr).consumeMData.isLambda then
        withBindingBodyUnusedName fun v => do
          pure (← `(goalLinePost| $label:ident $(⟨v⟩):ident . $(← delab))).raw
      else do pure (← `(goalLineTerm| $label:ident $(← delab):term)).raw
    | _ => do pure (← `(goalLineTerm| $label:ident $(← delab):term)).raw
  return ⟨mkNode ``goalLine #[line]⟩

@[delab app.Indirection.Entails]
def delabGoal : Delab := do
  guard ((← readThe SubExpr).pos == Pos.root)
  guard (← getPPOption (fun o => o.get pp.goal.block.name pp.goal.block.defValue))
  guard !(← getPPOption getPPExplicit)
  let e ← getExpr
  let n := e.getAppNumArgs
  guard (n ≥ 2)
  let rhs := (e.getAppArgs[n - 1]!).consumeMData
  let .const head _ := rhs.getAppFn | failure
  let some spec := (displayExt.getState (← getEnv)).find? head | failure
  let args := rhs.getAppArgs
  guard (args.size == spec.arity)
  let mut lines := #[]
  unless ((e.getAppArgs[n - 2]!).consumeMData).getAppFn.isConstOf ``Indirection.empSep do
    lines := lines.push (← withNaryArg (n - 2) (delabLine (mkIdent `CTX) .conj true))
  for f in spec.fields do
    if let some h := f.hide then
      if (args[f.idx]!.consumeMData).getAppFn.isConstOf h then continue
    lines := lines.push
      (← withNaryArg (n - 1) (withNaryArg f.idx (delabLine (mkIdent (.mkSimple f.label)) f.kind lines.isEmpty)))
  return ⟨← `(goalBlock| $(lines[0]!):goalLine $[$(lines.extract 1 lines.size):goalLine]*)⟩

end Indirection.GoalDisplay

module

public import Indirection.ProgramLogic.Hoare

public section

namespace Indirection

/-! ## Block display for triple goals

Turns on when the goal is of the form `entails ctx (Wp.hoare … P e Q E)`. -/

meta section BlockDisplay

open Lean PrettyPrinter Delaborator SubExpr

register_option pp.hoare.block : Bool := {
  defValue := true
  descr := "display a Hoare-triple goal as a PRE/POST/CODE block"
}

syntax hoarePost := (ident ". ")? term

syntax hoareBlock :=
  ("CTX " term ppLine)? "PRE " term ppLine "POST " hoarePost ppLine
  ("MASK " term ppLine)? "CODE " term

private def isEmpHead (e : Lean.Expr) : Bool :=
  let f := e.getAppFn
  f.isConstOf ``SepLogic.emp || f.isConstOf ``Indirection.empSep

@[delab app.Indirection.entails]
def delabHoareGoal : Delab := do
  guard ((← readThe SubExpr).pos == Pos.root)
  guard (← getPPOption (fun o => o.get pp.hoare.block.name pp.hoare.block.defValue))
  guard !(← getPPOption getPPExplicit)
  let e ← getExpr
  let n := e.getAppNumArgs
  guard (n ≥ 2)
  let rhs := (e.getAppArgs[n - 1]!).consumeMData
  let m := rhs.getAppNumArgs
  guard (rhs.getAppFn.isConstOf ``Indirection.Wp.hoare && m ≥ 4)
  let ctx? ← if isEmpHead (e.getAppArgs[n - 2]!).consumeMData then pure none
    else some <$> withNaryArg (n - 2) delab
  let mask? ← if ((rhs.getAppArgs[m - 1]!).consumeMData).getAppFn.isConstOf ``Top.top
    then pure none
    else some <$> withNaryArg (n - 1) (withNaryArg (m - 1) delab)
  let pre ← withNaryArg (n - 1) (withNaryArg (m - 4) delab)
  let code ← withNaryArg (n - 1) (withNaryArg (m - 3) delab)
  let post ← withNaryArg (n - 1) <| withNaryArg (m - 2) do
    if (← getExpr).consumeMData.isLambda then
      withBindingBodyUnusedName fun v => do
        let body ← delab
        `(hoarePost| $(⟨v⟩):ident . $body)
    else do
      let Q ← delab
      `(hoarePost| $Q:term)
  return ⟨← `(hoareBlock|
    $[CTX $ctx?:term]? PRE $pre POST $post $[MASK $mask?:term]? CODE $code)⟩

end BlockDisplay

end Indirection

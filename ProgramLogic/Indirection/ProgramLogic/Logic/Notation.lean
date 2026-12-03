module

public import Indirection.Base.Separation
public meta import Lean.Elab.Term

public section

namespace Indirection

open Generic

open Lean Elab Term Meta in
elab:25 "⊢ " Q:term:25 : term => do
  let mut cands : Array Lean.Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let isFunctor ←
      try
        let c ← mkAppOptM ``RAFunctor #[d.toExpr, none]
        pure (← synthInstance? c).isSome
      catch _ => pure false
    if isFunctor then cands := cands.push d.toExpr
  if h : cands.size = 1 then
    let m ← exprToSyntax cands[0]
    elabTerm (← `(Entails (empSep : $(mkIdent `HPred) $m) $Q)) none
  else
    elabTerm (← `(Entails empSep $Q)) none

end Indirection

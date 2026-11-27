import Lean

/-! # Pretty-printing combinators for HeapLang notation

Parser combinators which parse as no-ops and only affect how HeapLang
programs are displayed. They are used in the syntax declarations in `Notation.lean`.

- `hlGroup(p)` puts `p` in a formatting group. If `p` and its parent
  together contain two or more `let`s, the group is laid out vertically.
- `hlLine` is a line break: a hard newline inside a vertical group, and
  a soft one (a space if the group fits on one line) otherwise.
- `hlIsolate(p)` parenthesizes `p` on its own, so that precedence information
  from inside `p` does not cause the enclosing term to be parenthesized.

These are in their own file because parser aliases registered with
`initialize` are only usable in files which import this one. -/

namespace Indirection.LangNotation

open Lean Parser PrettyPrinter

def hlGroup (p : Parser) : Parser := p
def hlLine : Parser := skip
def hlIsolate (p : Parser) : Parser := p

def hlVertical : Name := `hl.vertical

partial def countLets (s : Syntax) : Nat :=
  s.getArgs.foldl (fun n a => n + countLets a)
    (if s.isOfKind `Indirection.LangNotation.hlLet then 1 else 0)

@[combinator_formatter hlGroup]
def hlGroup.formatter (p : Formatter) : Formatter := do
  let t := (← get).stxTrav
  let vertical := countLets t.cur + (t.parents.back?.elim 0 countLets) ≥ 2
  withReader (fun ctx => { ctx with options := ctx.options.setBool hlVertical vertical })
    (Formatter.group p)

@[combinator_parenthesizer hlGroup]
def hlGroup.parenthesizer (p : Parenthesizer) : Parenthesizer := p

@[combinator_formatter hlLine]
def hlLine.formatter : Formatter := do
  if (← read).options.getBool hlVertical then Formatter.pushWhitespace "\n"
  else Formatter.pushLine

@[combinator_parenthesizer hlLine]
def hlLine.parenthesizer : Parenthesizer := pure ()

@[combinator_formatter hlIsolate]
def hlIsolate.formatter (p : Formatter) : Formatter := p

@[combinator_parenthesizer hlIsolate]
def hlIsolate.parenthesizer (p : Parenthesizer) : Parenthesizer := do
  let st ← get
  p
  modify fun st1 => { st with stxTrav := st1.stxTrav, visitedToken := true }

initialize
  register_parser_alias hlGroup { stackSz? := none }
  register_parser_alias hlLine { stackSz? := some 0 }
  register_parser_alias hlIsolate { stackSz? := none }

end Indirection.LangNotation

import Lean

/-! # Pretty-printing combinators for ML-like notation

Parser combinators which parse as no-ops and only affect how object-language
programs are displayed. They are used in the syntax declarations in `Notation.lean`.

- `mlGroup(p)` puts `p` in a formatting group. If `p` and its parent
  together contain two or more `let`s, the group is laid out vertically.
- `mlLine` is a line break: a hard newline inside a vertical group, and
  a soft one (a space if the group fits on one line) otherwise.
- `mlIsolate(p)` parenthesizes `p` on its own, so that precedence information
  from inside `p` does not cause the enclosing term to be parenthesized.

These are in their own file because parser aliases registered with
`initialize` are only usable in files which import this one. -/

namespace Indirection.ML

open Lean Parser PrettyPrinter

def mlGroup (p : Parser) : Parser := p
def mlLine : Parser := skip
def mlIsolate (p : Parser) : Parser := p
def mlTilde : Parser := rawCh '~' (trailingWs := true)

def mlVertical : Name := `ml.vertical

partial def countLets (s : Syntax) : Nat :=
  s.getArgs.foldl (fun n a => n + countLets a)
    (if s.isOfKind `Indirection.ML.mlLet then 1 else 0)

@[combinator_formatter mlGroup]
def mlGroup.formatter (p : Formatter) : Formatter := do
  let t := (← get).stxTrav
  let vertical := countLets t.cur + (t.parents.back?.elim 0 countLets) ≥ 2
  withReader (fun ctx => { ctx with options := ctx.options.setBool mlVertical vertical })
    (Formatter.group p)

@[combinator_parenthesizer mlGroup]
def mlGroup.parenthesizer (p : Parenthesizer) : Parenthesizer := p

@[combinator_formatter mlLine]
def mlLine.formatter : Formatter := do
  if (← read).options.getBool mlVertical then Formatter.pushWhitespace "\n"
  else Formatter.pushLine

@[combinator_parenthesizer mlLine]
def mlLine.parenthesizer : Parenthesizer := pure ()

@[combinator_formatter mlIsolate]
def mlIsolate.formatter (p : Formatter) : Formatter := p

@[combinator_parenthesizer mlIsolate]
def mlIsolate.parenthesizer (p : Parenthesizer) : Parenthesizer := do
  let st ← get
  p
  modify fun st1 => { st with stxTrav := st1.stxTrav, visitedToken := true }

@[combinator_formatter mlTilde]
def mlTilde.formatter : Formatter := Formatter.rawCh.formatter '~'

@[combinator_parenthesizer mlTilde]
def mlTilde.parenthesizer : Parenthesizer := Parenthesizer.rawCh.parenthesizer '~'

initialize
  register_parser_alias mlGroup { stackSz? := none }
  register_parser_alias mlLine { stackSz? := some 0 }
  register_parser_alias mlIsolate { stackSz? := none }
  register_parser_alias mlTilde { stackSz? := some 1 }

end Indirection.ML

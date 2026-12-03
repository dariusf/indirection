import Indirection.ProgramLogic.ML.Binder
import Indirection.ProgramLogic.ML.Format
import Indirection.ProgramLogic.Logic.GHeapWorld

/-! # Notation for ML-like object languages

A parser and printer for terms of an ML-like object language.

- Expressions can be written/printed as `[e| …]`
- Values as `[v| …]`
- `~t` for splicing a Lean term

## Instantiating it for a language

```
namespace Notation

declare_ml_notation (expr := Expr) (val := Val)

end Notation
```

This generates a parser/printer for a type with at least these constructors:

```
mutual
inductive Expr : Type
  | val : Val → Expr
  | var : String → Expr
  | recf : Binder → Binder → Expr → Expr
  | app : Expr → Expr → Expr
  | letin : Binder → Expr → Expr → Expr
  | ifz : Expr → Expr → Expr → Expr
  | add : Expr → Expr → Expr
  | ref : Expr → Expr
  | load : Expr → Expr
  | store : Expr → Expr → Expr
  | cas : Expr → Expr → Expr → Expr
  | pair : Expr → Expr → Expr
  | fst : Expr → Expr
  | snd : Expr → Expr
  | inj1 : Expr → Expr
  | inj2 : Expr → Expr
  | case : Expr → Binder → Expr → Binder → Expr → Expr

inductive Val : Type
  | int : ℤ → Val
  | unit : Val
  | loc : Loc → Val
  | recv : Binder → Binder → Expr → Val
  | pairv : Val → Val → Val
  | inj1 : Val → Val
  | inj2 : Val → Val
end
```

Constructors are matched by name.
There is currently to supply a different name.
A missing constructor is an error.
Extra constructors are fine and can be given syntax with `ml_syntax`.

User should `open scoped Notation`, and only open one notation at once to avoid ambiguity.

## Extending the parser

`ml_syntax` adds one expression form.

```
ml_syntax:70 ppAllowUngrouped &"perform" ppHardSpace e:ml:max => Expr.doE e
ml_syntax:66 e1:ml:66 ppHardSpace "*" ppHardSpace e2:ppDedent(ml:67) => Expr.mul e1 e2
```

This generates the parser, macro rule, and printer.
Parentheses are inserted from the precedences.
Keywords are reserved. -/

namespace Indirection.ML

open Lean Elab Command PrettyPrinter Parenthesizer

declare_syntax_cat mlbinder
declare_syntax_cat ml (behavior := symbol)
declare_syntax_cat mlv (behavior := symbol)

syntax "_" : mlbinder
syntax ident : mlbinder
syntax ppAllowUngrouped mlTilde term:max : mlbinder

end Indirection.ML

open Indirection.ML in
syntax mlseq := sepBy1(ml, ";", ";" mlLine)

namespace Indirection.ML

open Lean Elab Command PrettyPrinter Parenthesizer

syntax:max num : ml
syntax:max "-" num : ml
syntax:max ident : ml
syntax:max "(" ")" : ml
syntax:max ppAllowUngrouped mlGroup("(" mlseq ")") : ml
syntax:max ppAllowUngrouped ppRealGroup("(" ml "," ppHardSpace ml ")") : ml
syntax:max ppAllowUngrouped mlTilde term:max : ml
syntax:max ppAllowUngrouped "!" ml:max : ml
syntax:max ppAllowUngrouped &"CAS" "(" ml "," ppHardSpace ml "," ppHardSpace ml ")" : ml
syntax:70 ml:70 ppHardSpace ppDedent(ml:max) : ml
syntax:70 ppAllowUngrouped &"ref" ppHardSpace ml:max : ml
syntax:70 ppAllowUngrouped &"fst" ppHardSpace ml:max : ml
syntax:70 ppAllowUngrouped &"snd" ppHardSpace ml:max : ml
syntax:70 ppAllowUngrouped &"inl" ppHardSpace ml:max : ml
syntax:70 ppAllowUngrouped &"inr" ppHardSpace ml:max : ml
syntax:65 ml:65 ppHardSpace "+" ppHardSpace ppDedent(ml:66) : ml
syntax:40 ml:41 ppHardSpace ":=" ppHardSpace ppDedent(ml:40) : ml
syntax ppAllowUngrouped
  mlGroup("fun" (ppHardSpace mlbinder)+ ppHardSpace "->" ppIndent(mlLine mlseq)) : ml
syntax ppAllowUngrouped
  mlGroup(&"rec" ppHardSpace mlbinder ppHardSpace mlbinder ppHardSpace "->"
    ppIndent(mlLine mlseq)) : ml
syntax (name := mlLet) ppAllowUngrouped
  "let" ppHardSpace mlbinder ppHardSpace "=" ppHardSpace ml ppHardSpace "in" mlLine mlseq : ml
syntax ppAllowUngrouped
  mlGroup(&"ifz" ppHardSpace ml ppHardSpace "then" ppHardSpace ml ppHardSpace "else"
    ppIndent(mlLine mlseq)) : ml
syntax ppAllowUngrouped
  mlGroup("match" ppHardSpace ml ppHardSpace "with"
    mlLine ("|" ppHardSpace)? &"inl" ppHardSpace mlbinder ppHardSpace "->" ppHardSpace
    ppIndent(mlseq)
    mlLine "|" ppHardSpace &"inr" ppHardSpace mlbinder ppHardSpace "->" ppHardSpace
    ppIndent(mlseq)) : ml

syntax:max num : mlv
syntax:max "-" num : mlv
syntax:max "(" ")" : mlv
syntax:max ppAllowUngrouped "(" mlv ")" : mlv
syntax:max ppAllowUngrouped "(" mlv "," ppHardSpace mlv ")" : mlv
syntax:max ppAllowUngrouped mlTilde term:max : mlv
syntax:70 ppAllowUngrouped &"inl" ppHardSpace mlv:max : mlv
syntax:70 ppAllowUngrouped &"inr" ppHardSpace mlv:max : mlv
syntax ppAllowUngrouped
  mlGroup("fun" (ppHardSpace mlbinder)+ ppHardSpace "->" ppIndent(mlLine mlseq)) : mlv
syntax ppAllowUngrouped
  mlGroup(&"rec" ppHardSpace mlbinder ppHardSpace mlbinder ppHardSpace "->"
    ppIndent(mlLine mlseq)) : mlv

@[category_parenthesizer ml]
def ml.parenthesizer : CategoryParenthesizer | prec => do
  maybeParenthesize `ml true (fun stx => Unhygienic.run `(ml| ($(⟨stx⟩):ml))) prec <|
    parenthesizeCategoryCore `ml prec

@[category_parenthesizer mlv]
def mlv.parenthesizer : CategoryParenthesizer | prec => do
  maybeParenthesize `mlv false (fun stx => Unhygienic.run `(mlv| ($(⟨stx⟩):mlv))) prec <|
    parenthesizeCategoryCore `mlv prec

elab:max "ml_anti% " t:term:max : term <= ty => do
  let e ← try
      Lean.Elab.Term.withSynthesize (Lean.Elab.Term.elabTerm t none)
    catch _ =>
      Lean.Elab.Term.elabTerm t ty
  Lean.Elab.Term.ensureHasType ty e

syntax:max "[mlb| " mlbinder "]" : term
syntax:max "[e1| " ml "]" : term
syntax:max ppAllowUngrouped mlGroup("[e|" ppIndent(mlLine mlIsolate(mlseq)) "]") : term
syntax:max ppAllowUngrouped "[v|" ppHardSpace mlIsolate(mlv) "]" : term

macro_rules
  | `([mlb| _]) => `(Binder.anon)
  | `([mlb| $x:ident]) => `(Binder.named $(Lean.quote x.getId.toString))
  | `([mlb| ~$t]) => `((ml_anti% $t : Binder))

macro_rules
  | `([e1| ($s:mlseq)]) => `([e| $s:mlseq])

macro_rules
  | `([v| ($v:mlv)]) => `([v| $v])

initialize reservedExt : SimplePersistentEnvExtension String (List String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun ss s => s :: ss
    addImportedFn := fun sss => sss.foldl (fun ss a => a.toList ++ ss)
      ["ref", "fst", "snd", "inl", "inr", "fun", "rec", "let", "ifz", "CAS", "in", "then", "else",
        "of", "if", "do", "at", "by", "from", "have", "show", "with", "match"]
  }

def isIdentLike (s : String) : Bool :=
  s.front.isAlpha && s.all (fun c => c.isAlphanum || c == '_')

def isMlIdent (env : Environment) (s : String) : Bool :=
  isIdentLike s && !(reservedExt.getState env).contains s

def isAnon (t : Term) : Bool :=
  match t.raw.getId with
  | .str _ "anon" => true
  | _ => false

def negNum? (t : Term) : Option NumLit :=
  if t.raw.isOfKind `«term-_» && t.raw[1].isOfKind numLitKind then some ⟨t.raw[1]⟩ else none

def stripCoe (t : Term) : Term :=
  if t.raw.getKind == `coeNotation then ⟨t.raw[1]⟩ else t

def unexpandInt (t : Term) : UnexpandM Term :=
  match t with
  | `($n:num) => `([v| $n:num])
  | _ =>
    match negNum? t with
    | some n => `([v| -$n:num])
    | none => `(↑$t)

def unexpandVal (v : Term) : UnexpandM Term :=
  match v with
  | `([v| $n:num]) => `([e| $n:num])
  | `([v| -$n:num]) => `([e| -$n:num])
  | `([v| ()]) => `([e| ()])
  | `([v| ~$t]) => `([e| ~$t])
  | `([v| $_]) => `([e| ~$v])
  | _ => if v.raw.getKind == `coeNotation then pure v else `(↑$v)

def toMlBinder (t : Term) : UnexpandM (TSyntax `mlbinder) :=
  if isAnon t then `(mlbinder| _) else
  match t with
  | `([mlb| $b]) => pure b
  | _ => `(mlbinder| ~$t)

def toSeq (t : Term) : UnexpandM (TSyntaxArray `ml) :=
  match t with
  | `([e| $es;*]) => pure es.getElems
  | _ => do pure #[← `(ml| ~$(stripCoe t))]

def toMl (t : Term) : UnexpandM (TSyntax `ml) := do
  let es ← toSeq t
  if h : es.size = 1 then pure es[0] else `(ml| ($es;*))

def toMlseq (t : Term) : UnexpandM (TSyntax ``mlseq) := do
  `(mlseq| $(← toSeq t);*)

def funParts (x : TSyntax `mlbinder) (es : TSyntaxArray `ml) :
    TSyntaxArray `mlbinder × TSyntaxArray `ml :=
  if h : es.size = 1 then
    match es[0] with
    | `(ml| fun $ys* -> $es';*) => (#[x] ++ ys, es'.getElems)
    | _ => (#[x], es)
  else (#[x], es)

def toMlv (t : Term) : UnexpandM (TSyntax `mlv) :=
  match t with
  | `([v| $v]) => pure v
  | _ => `(mlv| ~$(stripCoe t))

partial def rightOpen (s : Syntax) : Bool :=
  match s with
  | .node _ k args =>
    k == ``mlseq || (args.back?.map rightOpen).getD false
  | _ => false


partial def closeMl (e : TSyntax `ml) : UnexpandM (TSyntax `ml) := do
  let .node info kind args := e.raw | return e
  let some last := args.back? | return e
  if last.isOfKind ``mlseq then `(ml| ($e:ml))
  else if rightOpen last then
    return ⟨.node info kind (args.pop.push (← closeMl ⟨last⟩).raw)⟩
  else return e

def toMlClosed (t : Term) : UnexpandM (TSyntax `ml) := do
  closeMl (← toMl t)

open Delaborator SubExpr in
@[delab app.Indirection.Binder.named]
def delabNamed : Delab := do
  let e ← getExpr
  guard (e.getAppNumArgs == 1)
  match e.appArg! with
  | .lit (.strVal s) =>
    if isMlIdent (← getEnv) s then `([mlb| $(mkIdent (.mkSimple s)):ident])
    else withAppArg delab
  | _ => withAppArg delab

def mkBracket (e : TSyntax `ml) : UnexpandM Term :=
  `([e| $e:ml])

def argCat? (stx : Syntax) : Option Name :=
  (stx.find? fun s =>
    s.isIdent && [`ml, `mlseq, `mlbinder].contains s.getId.eraseMacroScopes).map
      (·.getId.eraseMacroScopes)

def isLayout (stx : Syntax) : CommandElabM Bool :=
  match stx with
  | `(stx| $id:ident) => do
    return (← Parser.getParserAliasInfo id.getId.eraseMacroScopes).stackSz? == some 0
  | _ => pure false

section
open Lean.Parser.Command

syntax "ml_syntax" (":" prec)? (ppSpace macroArg)* " => " ident (ppSpace ident)* : command

elab_rules : command
  | `(ml_syntax $[: $prec?]? $[$args:macroArg]* => $ctor $xs*) => do
    let (stxParts, patArgs) := (← args.mapM expandMacroArg).unzip
    let mut cats : Std.HashMap Name Name := {}
    let mut parts : Array Term := #[]
    let mut atoms : Array String := #[]
    for arg in args do
      match arg with
      | `(macroArg| $id:ident:$stx) =>
        let some cat := argCat? stx
          | throwErrorAt stx "expected an ml, mlseq or mlbinder argument"
        cats := cats.insert id.getId cat
        parts := parts.push (← match cat with
          | `mlseq => `((← Indirection.ML.toMlseq $id).raw)
          | `mlbinder => `((← Indirection.ML.toMlBinder $id).raw)
          | _ =>
            if parts.isEmpty then `((← Indirection.ML.toMlClosed $id).raw)
            else `((← Indirection.ML.toMl $id).raw))
      | `(macroArg| $s:str) | `(macroArg| &$s:str) =>
        let a := s.getString.trimAscii.toString
        if isIdentLike a then atoms := atoms.push a
        parts := parts.push (← `(Lean.mkAtom $(quote a)))
      | `(macroArg| $stx:stx) =>
        unless ← isLayout stx do throwErrorAt stx "this argument needs a name"
        parts := parts.push (← `(Lean.mkNode Lean.groupKind #[]))
      | _ => throwUnsupportedSyntax
    unless xs.size == cats.size && xs.all (cats.contains ·.getId) do
      throwErrorAt ctor "the constructor must be applied to each named argument exactly once"
    let kind ← elabSyntax (← `(syntax$[:$prec?]? $[$stxParts]* : ml))
    modifyEnv fun env => atoms.foldl reservedExt.addEntry env
    let pat : TSyntax `ml := ⟨mkNode kind patArgs⟩
    let rhsArgs : Array Term ← xs.mapM fun (x : Ident) => do
      let y ← `(⟨TSyntax.raw $x⟩)
      match cats[x.getId]! with
      | `mlseq => `([e| $(⟨Syntax.mkAntiquotNode ``mlseq y⟩):mlseq])
      | `mlbinder => `([mlb| $(⟨Syntax.mkAntiquotNode `mlbinder y (isPseudoKind := true)⟩):mlbinder])
      | _ => `([e1| $(⟨Syntax.mkAntiquotNode `ml y (isPseudoKind := true)⟩):ml])
    let argPats : Array Term := xs.map fun x => ⟨Syntax.mkAntiquotNode `term x (isPseudoKind := true)⟩
    elabCommand (← `(scoped macro_rules | `([e1| $pat]) => `($ctor $rhsArgs*)))
    elabCommand (← `(
      @[app_unexpander $ctor] def unexpand : Lean.PrettyPrinter.Unexpander
        | `($$_ $argPats*) => do
          Indirection.ML.mkBracket ⟨Lean.mkNode $(quote kind) #[$parts,*]⟩
        | _ => throw ()))

end

def inductiveOf (n : Name) : CommandElabM Name := do
  match (← getEnv).find? n with
  | some (.defnInfo d) =>
    let .const c _ := d.value | throwError "{n} is not an inductive type"
    return c
  | _ => return n

set_option hygiene false in
elab "declare_ml_notation " "(" &"expr" " := " e:ident ")" " (" &"val" " := " v:ident ")" : command => do
  let Et := mkIdent (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo e)
  let Vt := mkIdent (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo v)
  let E ← inductiveOf Et.getId
  let V ← inductiveOf Vt.getId
  let appVar := mkIdent (`app ++ E.str "var")
  let e_add := mkIdent (E.str "add")
  let e_app := mkIdent (E.str "app")
  let e_cas := mkIdent (E.str "cas")
  let e_case := mkIdent (E.str "case")
  let e_fst := mkIdent (E.str "fst")
  let e_ifz := mkIdent (E.str "ifz")
  let e_inj1 := mkIdent (E.str "inj1")
  let e_inj2 := mkIdent (E.str "inj2")
  let e_letin := mkIdent (E.str "letin")
  let e_load := mkIdent (E.str "load")
  let e_pair := mkIdent (E.str "pair")
  let e_recf := mkIdent (E.str "recf")
  let e_ref := mkIdent (E.str "ref")
  let e_snd := mkIdent (E.str "snd")
  let e_store := mkIdent (E.str "store")
  let e_val := mkIdent (E.str "val")
  let e_var := mkIdent (E.str "var")
  let v_inj1 := mkIdent (V.str "inj1")
  let v_inj2 := mkIdent (V.str "inj2")
  let v_int := mkIdent (V.str "int")
  let v_loc := mkIdent (V.str "loc")
  let v_pairv := mkIdent (V.str "pairv")
  let v_recv := mkIdent (V.str "recv")
  let v_unit := mkIdent (V.str "unit")
  elabCommand (← `(
    scoped instance : Coe Loc $Vt := ⟨$v_loc⟩
    scoped instance : Coe Int $Vt := ⟨$v_int⟩
    scoped instance : Coe $Vt $Et := ⟨$e_val⟩

    scoped macro_rules
      | `([e| $$es;*]) => do
        let es := es.getElems
        let mut r ← `([e1| $$(es.back!)])
        for e in es.pop.reverse do
          r ← `($e_letin Indirection.Binder.anon [e1| $$e] $$r)
        return r

    scoped macro_rules
      | `([e1| $$n:num]) => `($e_val ($v_int $$n))
      | `([e1| -$$n:num]) => `($e_val ($v_int (-$$n)))
      | `([e1| $$x:ident]) => `($e_var $$(Lean.quote x.getId.toString))
      | `([e1| ()]) => `($e_val $v_unit)
      | `([e1| ($$e1, $$e2)]) => `($e_pair [e1| $$e1] [e1| $$e2])
      | `([e1| ~$$t]) => `((ml_anti% $$t : $Et))
      | `([e1| !$$e]) => `($e_load [e1| $$e])
      | `([e1| CAS($$e1, $$e2, $$e3)]) => `($e_cas [e1| $$e1] [e1| $$e2] [e1| $$e3])
      | `([e1| $$e1 $$e2]) => `($e_app [e1| $$e1] [e1| $$e2])
      | `([e1| ref $$e]) => `($e_ref [e1| $$e])
      | `([e1| fst $$e]) => `($e_fst [e1| $$e])
      | `([e1| snd $$e]) => `($e_snd [e1| $$e])
      | `([e1| inl $$e]) => `($e_inj1 [e1| $$e])
      | `([e1| inr $$e]) => `($e_inj2 [e1| $$e])
      | `([e1| $$e1 + $$e2]) => `($e_add [e1| $$e1] [e1| $$e2])
      | `([e1| $$e1 := $$e2]) => `($e_store [e1| $$e1] [e1| $$e2])
      | `([e1| fun $$xs* -> $$s:mlseq]) =>
        let x := xs[0]!
        let xs := xs.extract 1
        if xs.isEmpty then `($e_recf Indirection.Binder.anon [mlb| $$x] [e| $$s:mlseq])
        else `($e_recf Indirection.Binder.anon [mlb| $$x] [e1| fun $$xs* -> $$s:mlseq])
      | `([e1| rec $$f $$x -> $$s:mlseq]) => `($e_recf [mlb| $$f] [mlb| $$x] [e| $$s:mlseq])
      | `([e1| let $$x = $$e1 in $$s:mlseq]) =>
        `($e_letin [mlb| $$x] [e1| $$e1] [e| $$s:mlseq])
      | `([e1| ifz $$e then $$e1 else $$s:mlseq]) =>
        `($e_ifz [e1| $$e] [e1| $$e1] [e| $$s:mlseq])
      | `([e1| match $$e with $$[|]? inl $$x1 -> $$s1:mlseq | inr $$x2 -> $$s2:mlseq]) =>
        `($e_case [e1| $$e] [mlb| $$x1] [e| $$s1:mlseq] [mlb| $$x2] [e| $$s2:mlseq])

    scoped macro_rules
      | `([v| $$n:num]) => `($v_int $$n)
      | `([v| -$$n:num]) => `($v_int (-$$n))
      | `([v| ()]) => `($v_unit)
      | `([v| ($$v1, $$v2)]) => `($v_pairv [v| $$v1] [v| $$v2])
      | `([v| ~$$t]) => `((ml_anti% $$t : $Vt))
      | `([v| inl $$v]) => `($v_inj1 [v| $$v])
      | `([v| inr $$v]) => `($v_inj2 [v| $$v])
      | `([v| fun $$xs* -> $$s:mlseq]) =>
        let x := xs[0]!
        let xs := xs.extract 1
        if xs.isEmpty then `($v_recv Indirection.Binder.anon [mlb| $$x] [e| $$s:mlseq])
        else `($v_recv Indirection.Binder.anon [mlb| $$x] [e1| fun $$xs* -> $$s:mlseq])
      | `([v| rec $$f $$x -> $$s:mlseq]) => `($v_recv [mlb| $$f] [mlb| $$x] [e| $$s:mlseq])

    section
    open Lean PrettyPrinter Delaborator SubExpr Indirection.ML

    @[app_unexpander $v_int]
    def unexpandIntV : Unexpander
      | `($$_ $$t) => unexpandInt t
      | _ => throw ()


    @[app_unexpander $v_loc]
    def unexpandLocV : Unexpander
      | `($$_ $$l) => `(↑$$l)
      | _ => throw ()

    @[app_unexpander $v_unit]
    def unexpandUnitV : Unexpander
      | `($$_) => `([v| ()])

    @[app_unexpander $v_recv]
    def unexpandRecV : Unexpander
      | `($$_ $$f $$x $$e) => do
        let x ← toMlBinder x
        let es ← toSeq e
        if isAnon f then
          let (xs, es) := funParts x es
          `([v| fun $$xs* -> $$es;*])
        else do
          let f ← toMlBinder f
          `([v| rec $$f $$x -> $$es;*])
      | _ => throw ()

    @[app_unexpander $v_pairv]
    def unexpandPairV : Unexpander
      | `($$_ $$v1 $$v2) => do `([v| ($$(← toMlv v1), $$(← toMlv v2))])
      | _ => throw ()

    @[app_unexpander $v_inj1]
    def unexpandInlV : Unexpander
      | `($$_ $$v) => do `([v| inl $$(← toMlv v)])
      | _ => throw ()

    @[app_unexpander $v_inj2]
    def unexpandInrV : Unexpander
      | `($$_ $$v) => do `([v| inr $$(← toMlv v)])
      | _ => throw ()

    @[app_unexpander $e_val]
    def unexpandValE : Unexpander
      | `($$_ $$v) => unexpandVal v
      | _ => throw ()

    @[app_unexpander $e_recf]
    def unexpandRecE : Unexpander
      | `($$_ $$f $$x $$e) => do
        let x ← toMlBinder x
        let es ← toSeq e
        if isAnon f then
          let (xs, es) := funParts x es
          `([e| fun $$xs* -> $$es;*])
        else do
          let f ← toMlBinder f
          `([e| rec $$f $$x -> $$es;*])
      | _ => throw ()

    @[app_unexpander $e_app]
    def unexpandAppE : Unexpander
      | `($$_ $$e1 $$e2) => do `([e| $$(← toMlClosed e1) $$(← toMl e2)])
      | _ => throw ()

    @[app_unexpander $e_letin]
    def unexpandLetE : Unexpander
      | `($$_ $$x $$e1 $$e2) => do
        let es ← toSeq e2
        if isAnon x then
          let es := #[← toMlClosed e1] ++ es
          `([e| $$es;*])
        else `([e| let $$(← toMlBinder x) = $$(← toMl e1) in $$es;*])
      | _ => throw ()

    @[app_unexpander $e_ifz]
    def unexpandIfzE : Unexpander
      | `($$_ $$e $$e1 $$e2) => do
        let es ← toSeq e2
        `([e| ifz $$(← toMl e) then $$(← toMl e1) else $$es;*])
      | _ => throw ()

    @[app_unexpander $e_add]
    def unexpandAddE : Unexpander
      | `($$_ $$e1 $$e2) => do `([e| $$(← toMlClosed e1) + $$(← toMl e2)])
      | _ => throw ()

    @[app_unexpander $e_ref]
    def unexpandRefE : Unexpander
      | `($$_ $$e) => do `([e| ref $$(← toMl e)])
      | _ => throw ()

    @[app_unexpander $e_load]
    def unexpandLoadE : Unexpander
      | `($$_ $$e) => do `([e| !$$(← toMl e)])
      | _ => throw ()

    @[app_unexpander $e_store]
    def unexpandStoreE : Unexpander
      | `($$_ $$e1 $$e2) => do `([e| $$(← toMlClosed e1) := $$(← toMl e2)])
      | _ => throw ()

    @[app_unexpander $e_cas]
    def unexpandCasE : Unexpander
      | `($$_ $$e1 $$e2 $$e3) => do `([e| CAS($$(← toMl e1), $$(← toMl e2), $$(← toMl e3))])
      | _ => throw ()

    @[app_unexpander $e_pair]
    def unexpandPairE : Unexpander
      | `($$_ $$e1 $$e2) => do `([e| ($$(← toMl e1), $$(← toMl e2))])
      | _ => throw ()

    @[app_unexpander $e_fst]
    def unexpandFstE : Unexpander
      | `($$_ $$e) => do `([e| fst $$(← toMl e)])
      | _ => throw ()

    @[app_unexpander $e_snd]
    def unexpandSndE : Unexpander
      | `($$_ $$e) => do `([e| snd $$(← toMl e)])
      | _ => throw ()

    @[app_unexpander $e_inj1]
    def unexpandInlE : Unexpander
      | `($$_ $$e) => do `([e| inl $$(← toMl e)])
      | _ => throw ()

    @[app_unexpander $e_inj2]
    def unexpandInrE : Unexpander
      | `($$_ $$e) => do `([e| inr $$(← toMl e)])
      | _ => throw ()

    @[app_unexpander $e_case]
    def unexpandCaseE : Unexpander
      | `($$_ $$e $$x1 $$e1 $$x2 $$e2) => do
        let es1 ← toSeq e1
        let es2 ← toSeq e2
        `([e| match $$(← toMl e) with | inl $$(← toMlBinder x1) -> $$es1;*
          | inr $$(← toMlBinder x2) -> $$es2;*])
      | _ => throw ()

    @[delab $appVar]
    def delabVarE : Delab := do
      let e ← getExpr
      guard (e.getAppNumArgs == 1)
      let .lit (.strVal s) := e.appArg! | failure
      guard (isMlIdent (← getEnv) s)
      `([e| $$(mkIdent (.mkSimple s)):ident])

    end))

end Indirection.ML

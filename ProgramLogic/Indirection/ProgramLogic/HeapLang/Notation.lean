import Indirection.ProgramLogic.HeapLang.Rules
import Indirection.ProgramLogic.HeapLang.Format
import Indirection.ProgramLogic.HoareDisplay

/-! # HeapLang notation and parser -/

namespace Indirection

/-! ## Object language

`open scoped LangNotation` to use. -/

namespace LangNotation

@[coe, reducible] def locE (l : Loc) : Expr := .val (.loc l)
@[coe, reducible] def intE (n : ℤ) : Expr := .val (.int n)
@[coe, reducible] def valE (v : Val) : Expr := .val v
@[coe, reducible] def locV (l : Loc) : Val := .loc l
@[coe, reducible] def intV (n : ℤ) : Val := .int n

scoped instance : Coe Loc Expr := ⟨locE⟩
scoped instance : Coe ℤ Expr := ⟨intE⟩
scoped instance : Coe Val Expr := ⟨valE⟩
scoped instance : Coe Loc Val := ⟨locV⟩
scoped instance : Coe ℤ Val := ⟨intV⟩

scoped instance (n : Nat) : OfNat Val n := ⟨.int (OfNat.ofNat n)⟩

@[simp] theorem ofNat_val (n : Nat) [n.AtLeastTwo] :
    (OfNat.ofNat n : Val) = .int (OfNat.ofNat n) := rfl
@[simp] theorem zero_val : (0 : Val) = .int 0 := rfl
@[simp] theorem one_val : (1 : Val) = .int 1 := rfl

scoped instance (n : Nat) : OfNat Expr n := ⟨.val (.int n)⟩

@[simp] theorem ofNat_expr (n : Nat) [n.AtLeastTwo] :
    (OfNat.ofNat n : Expr) = .val (.int (OfNat.ofNat n)) := rfl
@[simp] theorem zero_expr : (0 : Expr) = .val (.int 0) := rfl
@[simp] theorem one_expr : (1 : Expr) = .val (.int 1) := rfl

declare_syntax_cat hlbinder
declare_syntax_cat hl (behavior := symbol)
declare_syntax_cat hlv (behavior := symbol)

syntax "_" : hlbinder
syntax ident : hlbinder
syntax ppAllowUngrouped "~" term:max : hlbinder

syntax hlseq := sepBy1(hl, ";", ";" hlLine)

syntax:max num : hl
syntax:max "-" num : hl
syntax:max ident : hl
syntax:max "(" ")" : hl
syntax:max ppAllowUngrouped hlGroup("(" hlseq ")") : hl
syntax:max ppAllowUngrouped ppRealGroup("(" hl "," ppHardSpace hl ")") : hl
syntax:max ppAllowUngrouped "~" term:max : hl
syntax:max ppAllowUngrouped "!" hl:max : hl
syntax:max ppAllowUngrouped &"CAS" "(" hl "," ppHardSpace hl "," ppHardSpace hl ")" : hl
syntax:max ppAllowUngrouped &"FAA" "(" hl "," ppHardSpace hl ")" : hl
syntax:70 hl:70 ppHardSpace ppDedent(hl:max) : hl
syntax:70 ppAllowUngrouped &"ref" ppHardSpace hl:max : hl
syntax:70 ppAllowUngrouped &"fork" ppHardSpace hl:max : hl
syntax:70 ppAllowUngrouped &"fst" ppHardSpace hl:max : hl
syntax:70 ppAllowUngrouped &"snd" ppHardSpace hl:max : hl
syntax:70 ppAllowUngrouped &"inl" ppHardSpace hl:max : hl
syntax:70 ppAllowUngrouped &"inr" ppHardSpace hl:max : hl
syntax:66 hl:66 ppHardSpace "*" ppHardSpace ppDedent(hl:67) : hl
syntax:65 hl:65 ppHardSpace "+" ppHardSpace ppDedent(hl:66) : hl
syntax:60 hl:61 ppHardSpace "≤" ppHardSpace ppDedent(hl:61) : hl
syntax:60 hl:61 ppHardSpace "<=" ppHardSpace ppDedent(hl:61) : hl
syntax:60 hl:61 ppHardSpace "=" ppHardSpace ppDedent(hl:61) : hl
syntax:40 hl:41 ppHardSpace ":=" ppHardSpace ppDedent(hl:40) : hl
syntax ppAllowUngrouped
  hlGroup("fun" ppHardSpace hlbinder ppHardSpace "->" ppIndent(hlLine hlseq)) : hl
syntax ppAllowUngrouped
  hlGroup(&"rec" ppHardSpace hlbinder ppHardSpace hlbinder ppHardSpace "->"
    ppIndent(hlLine hlseq)) : hl
syntax (name := hlLet) ppAllowUngrouped
  "let" ppHardSpace hlbinder ppHardSpace "=" ppHardSpace hl ppHardSpace "in" hlLine hlseq : hl
syntax ppAllowUngrouped
  hlGroup(&"ifz" ppHardSpace hl ppHardSpace "then" ppHardSpace hl ppHardSpace "else"
    ppIndent(hlLine hlseq)) : hl
syntax ppAllowUngrouped
  hlGroup("match" ppHardSpace hl ppHardSpace "with"
    hlLine ("|" ppHardSpace)? &"inl" ppHardSpace hlbinder ppHardSpace "->" ppHardSpace
    ppIndent(hlseq)
    hlLine "|" ppHardSpace &"inr" ppHardSpace hlbinder ppHardSpace "->" ppHardSpace
    ppIndent(hlseq)) : hl

syntax:max num : hlv
syntax:max "-" num : hlv
syntax:max "(" ")" : hlv
syntax:max ppAllowUngrouped "(" hlv ")" : hlv
syntax:max ppAllowUngrouped "(" hlv "," ppHardSpace hlv ")" : hlv
syntax:max ppAllowUngrouped "~" term:max : hlv
syntax:70 ppAllowUngrouped &"inl" ppHardSpace hlv:max : hlv
syntax:70 ppAllowUngrouped &"inr" ppHardSpace hlv:max : hlv
syntax ppAllowUngrouped
  hlGroup("fun" ppHardSpace hlbinder ppHardSpace "->" ppIndent(hlLine hlseq)) : hlv
syntax ppAllowUngrouped
  hlGroup(&"rec" ppHardSpace hlbinder ppHardSpace hlbinder ppHardSpace "->"
    ppIndent(hlLine hlseq)) : hlv

scoped elab:max "hl_anti% " t:term:max : term <= ty => do
  let e ← try
      Lean.Elab.Term.withSynthesize (Lean.Elab.Term.elabTerm t none)
    catch _ =>
      Lean.Elab.Term.elabTerm t ty
  Lean.Elab.Term.ensureHasType ty e

scoped syntax:max "[hlb| " hlbinder "]" : term
scoped syntax:max "[e1| " hl "]" : term
scoped syntax:max ppAllowUngrouped hlGroup("[e|" ppIndent(hlLine hlIsolate(hlseq)) "]") : term
scoped syntax:max ppAllowUngrouped "[v|" ppHardSpace hlIsolate(hlv) "]" : term

macro_rules
  | `([hlb| _]) => `(Binder.anon)
  | `([hlb| $x:ident]) => `(Binder.named $(Lean.quote x.getId.toString))
  | `([hlb| ~$t]) => `((hl_anti% $t : Binder))

macro_rules
  | `([e| $es;*]) => do
    let es := es.getElems
    let mut r ← `([e1| $(es.back!)])
    for e in es.pop.reverse do
      r ← `(Lang.Expr.letin Binder.anon [e1| $e] $r)
    return r

macro_rules
  | `([e1| $n:num]) => `(Lang.Expr.val (Lang.Val.int $n))
  | `([e1| -$n:num]) => `(Lang.Expr.val (Lang.Val.int (-$n)))
  | `([e1| $x:ident]) => `(Lang.Expr.var $(Lean.quote x.getId.toString))
  | `([e1| ()]) => `(Lang.Expr.val Lang.Val.unit)
  | `([e1| ($s:hlseq)]) => `([e| $s:hlseq])
  | `([e1| ($e1, $e2)]) => `(Lang.Expr.pair [e1| $e1] [e1| $e2])
  | `([e1| ~$t]) => `((hl_anti% $t : Expr))
  | `([e1| !$e]) => `(Lang.Expr.load [e1| $e])
  | `([e1| CAS($e1, $e2, $e3)]) => `(Lang.Expr.cas [e1| $e1] [e1| $e2] [e1| $e3])
  | `([e1| FAA($e1, $e2)]) => `(Lang.Expr.faa [e1| $e1] [e1| $e2])
  | `([e1| $e1 $e2]) => `(Lang.Expr.app [e1| $e1] [e1| $e2])
  | `([e1| ref $e]) => `(Lang.Expr.ref [e1| $e])
  | `([e1| fork $e]) => `(Lang.Expr.fork [e1| $e])
  | `([e1| fst $e]) => `(Lang.Expr.fst [e1| $e])
  | `([e1| snd $e]) => `(Lang.Expr.snd [e1| $e])
  | `([e1| inl $e]) => `(Lang.Expr.inj1 [e1| $e])
  | `([e1| inr $e]) => `(Lang.Expr.inj2 [e1| $e])
  | `([e1| $e1 * $e2]) => `(Lang.Expr.mul [e1| $e1] [e1| $e2])
  | `([e1| $e1 + $e2]) => `(Lang.Expr.add [e1| $e1] [e1| $e2])
  | `([e1| $e1 ≤ $e2]) => `(Lang.Expr.le [e1| $e1] [e1| $e2])
  | `([e1| $e1 <= $e2]) => `(Lang.Expr.le [e1| $e1] [e1| $e2])
  | `([e1| $e1 = $e2]) => `(Lang.Expr.eq [e1| $e1] [e1| $e2])
  | `([e1| $e1 := $e2]) => `(Lang.Expr.store [e1| $e1] [e1| $e2])
  | `([e1| fun $x -> $s:hlseq]) => `(Lang.Expr.recf Binder.anon [hlb| $x] [e| $s:hlseq])
  | `([e1| rec $f $x -> $s:hlseq]) => `(Lang.Expr.recf [hlb| $f] [hlb| $x] [e| $s:hlseq])
  | `([e1| let $x = $e1 in $s:hlseq]) =>
    `(Lang.Expr.letin [hlb| $x] [e1| $e1] [e| $s:hlseq])
  | `([e1| ifz $e then $e1 else $s:hlseq]) =>
    `(Lang.Expr.ifz [e1| $e] [e1| $e1] [e| $s:hlseq])
  | `([e1| match $e with $[|]? inl $x1 -> $s1:hlseq | inr $x2 -> $s2:hlseq]) =>
    `(Lang.Expr.case [e1| $e] [hlb| $x1] [e| $s1:hlseq] [hlb| $x2] [e| $s2:hlseq])

macro_rules
  | `([v| $n:num]) => `(Lang.Val.int $n)
  | `([v| -$n:num]) => `(Lang.Val.int (-$n))
  | `([v| ()]) => `(Lang.Val.unit)
  | `([v| ($v)]) => `([v| $v])
  | `([v| ($v1, $v2)]) => `(Lang.Val.pairv [v| $v1] [v| $v2])
  | `([v| ~$t]) => `((hl_anti% $t : Val))
  | `([v| inl $v]) => `(Lang.Val.inj1 [v| $v])
  | `([v| inr $v]) => `(Lang.Val.inj2 [v| $v])
  | `([v| fun $x -> $s:hlseq]) => `(Lang.Val.recv Binder.anon [hlb| $x] [e| $s:hlseq])
  | `([v| rec $f $x -> $s:hlseq]) => `(Lang.Val.recv [hlb| $f] [hlb| $x] [e| $s:hlseq])

section Unexpand

open Lean PrettyPrinter

def hlReserved : List String :=
  ["ref", "fork", "fst", "snd", "inl", "inr", "fun", "rec", "let", "ifz", "CAS", "FAA",
    "in", "then", "else", "of", "if", "do", "at", "by", "from", "have", "show", "with", "match"]

def isHlIdent (s : String) : Bool :=
  s.front.isAlpha && s.all (fun c => c.isAlphanum || c == '_') && !hlReserved.contains s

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

def toHlBinder (t : Term) : UnexpandM (TSyntax `hlbinder) :=
  if isAnon t then `(hlbinder| _) else
  match t with
  | `($s:str) =>
    if isHlIdent s.getString then `(hlbinder| $(mkIdent (.mkSimple s.getString)):ident)
    else `(hlbinder| ~$t)
  | _ => `(hlbinder| ~$t)

def toSeq (t : Term) : UnexpandM (TSyntaxArray `hl) :=
  match t with
  | `([e| $es;*]) => pure es.getElems
  | _ => do pure #[← `(hl| ~$(stripCoe t))]

def toHl (t : Term) : UnexpandM (TSyntax `hl) := do
  let es ← toSeq t
  if h : es.size = 1 then pure es[0] else `(hl| ($es;*))

def toHlv (t : Term) : UnexpandM (TSyntax `hlv) :=
  match t with
  | `([v| $v]) => pure v
  | _ => `(hlv| ~$(stripCoe t))

partial def hlInfo (e : TSyntax `hl) : Nat × Bool :=
  match e with
  | `(hl| $_ $_) | `(hl| ref $_) | `(hl| fork $_) | `(hl| fst $_) | `(hl| snd $_)
  | `(hl| inl $_) | `(hl| inr $_) => (70, false)
  | `(hl| $_ * $e2) => (66, (hlInfo e2).2)
  | `(hl| $_ + $e2) => (65, (hlInfo e2).2)
  | `(hl| $_ ≤ $e2) | `(hl| $_ <= $e2) | `(hl| $_ = $e2) => (60, (hlInfo e2).2)
  | `(hl| $_ := $e2) => (40, (hlInfo e2).2)
  | `(hl| fun $_ -> $_:hlseq) | `(hl| rec $_ $_ -> $_:hlseq) | `(hl| let $_ = $_ in $_:hlseq)
  | `(hl| ifz $_ then $_ else $_:hlseq)
  | `(hl| match $_ with $[|]? inl $_ -> $_:hlseq | inr $_ -> $_:hlseq) => (1023, true)
  | _ => (1024, false)

partial def hlClose (e : TSyntax `hl) : UnexpandM (TSyntax `hl) :=
  if !(hlInfo e).2 then pure e else
  match e with
  | `(hl| $e1 * $e2) => do `(hl| $e1 * $(← hlClose e2))
  | `(hl| $e1 + $e2) => do `(hl| $e1 + $(← hlClose e2))
  | `(hl| $e1 ≤ $e2) => do `(hl| $e1 ≤ $(← hlClose e2))
  | `(hl| $e1 <= $e2) => do `(hl| $e1 <= $(← hlClose e2))
  | `(hl| $e1 = $e2) => do `(hl| $e1 = $(← hlClose e2))
  | `(hl| $e1 := $e2) => do `(hl| $e1 := $(← hlClose e2))
  | _ => `(hl| ($e:hl))

def hlWrap (e : TSyntax `hl) (prec : Nat) (last : Bool := false) : UnexpandM (TSyntax `hl) :=
  if (hlInfo e).1 < prec then `(hl| ($e:hl)) else if last then pure e else hlClose e

def hlArg (t : Term) (prec : Nat) (last : Bool := false) : UnexpandM (TSyntax `hl) := do
  hlWrap (← toHl t) prec last

def hlvArg (t : Term) : UnexpandM (TSyntax `hlv) := do
  let v ← toHlv t
  match v with
  | `(hlv| inl $_) | `(hlv| inr $_) | `(hlv| fun $_ -> $_:hlseq)
  | `(hlv| rec $_ $_ -> $_:hlseq) =>
    `(hlv| ($v))
  | _ => pure v

@[app_unexpander Lang.Val.int]
def unexpandIntV : Unexpander
  | `($_ $t) => unexpandInt t
  | _ => throw ()


@[app_unexpander Lang.Val.loc]
def unexpandLocV : Unexpander
  | `($_ $l) => `(↑$l)
  | _ => throw ()

@[app_unexpander Lang.Val.unit]
def unexpandUnitV : Unexpander
  | `($_) => `([v| ()])

@[app_unexpander Lang.Val.recv]
def unexpandRecV : Unexpander
  | `($_ $f $x $e) => do
    let x ← toHlBinder x
    let es ← toSeq e
    if isAnon f then `([v| fun $x -> $es;*]) else do
      let f ← toHlBinder f
      `([v| rec $f $x -> $es;*])
  | _ => throw ()

@[app_unexpander Lang.Val.pairv]
def unexpandPairV : Unexpander
  | `($_ $v1 $v2) => do `([v| ($(← toHlv v1), $(← toHlv v2))])
  | _ => throw ()

@[app_unexpander Lang.Val.inj1]
def unexpandInlV : Unexpander
  | `($_ $v) => do `([v| inl $(← hlvArg v)])
  | _ => throw ()

@[app_unexpander Lang.Val.inj2]
def unexpandInrV : Unexpander
  | `($_ $v) => do `([v| inr $(← hlvArg v)])
  | _ => throw ()

@[app_unexpander Lang.Expr.val]
def unexpandValE : Unexpander
  | `($_ $v) => unexpandVal v
  | _ => throw ()

@[app_unexpander Lang.Expr.var]
def unexpandVarE : Unexpander
  | `($_ $s:str) =>
    if isHlIdent s.getString then `([e| $(mkIdent (.mkSimple s.getString)):ident])
    else throw ()
  | _ => throw ()

@[app_unexpander Lang.Expr.recf]
def unexpandRecE : Unexpander
  | `($_ $f $x $e) => do
    let x ← toHlBinder x
    let es ← toSeq e
    if isAnon f then `([e| fun $x -> $es;*]) else do
      let f ← toHlBinder f
      `([e| rec $f $x -> $es;*])
  | _ => throw ()

@[app_unexpander Lang.Expr.app]
def unexpandAppE : Unexpander
  | `($_ $e1 $e2) => do `([e| $(← hlArg e1 70) $(← hlArg e2 1024)])
  | _ => throw ()

@[app_unexpander Lang.Expr.letin]
def unexpandLetE : Unexpander
  | `($_ $x $e1 $e2) => do
    let es ← toSeq e2
    if isAnon x then
      let es := #[← hlClose (← toHl e1)] ++ es
      `([e| $es;*])
    else `([e| let $(← toHlBinder x) = $(← toHl e1) in $es;*])
  | _ => throw ()

@[app_unexpander Lang.Expr.ifz]
def unexpandIfzE : Unexpander
  | `($_ $e $e1 $e2) => do
    let es ← toSeq e2
    `([e| ifz $(← toHl e) then $(← toHl e1) else $es;*])
  | _ => throw ()

@[app_unexpander Lang.Expr.add]
def unexpandAddE : Unexpander
  | `($_ $e1 $e2) => do `([e| $(← hlArg e1 65) + $(← hlArg e2 66 true)])
  | _ => throw ()

@[app_unexpander Lang.Expr.mul]
def unexpandMulE : Unexpander
  | `($_ $e1 $e2) => do `([e| $(← hlArg e1 66) * $(← hlArg e2 67 true)])
  | _ => throw ()

@[app_unexpander Lang.Expr.le]
def unexpandLeE : Unexpander
  | `($_ $e1 $e2) => do `([e| $(← hlArg e1 61) ≤ $(← hlArg e2 61 true)])
  | _ => throw ()

@[app_unexpander Lang.Expr.eq]
def unexpandEqE : Unexpander
  | `($_ $e1 $e2) => do `([e| $(← hlArg e1 61) = $(← hlArg e2 61 true)])
  | _ => throw ()

@[app_unexpander Lang.Expr.ref]
def unexpandRefE : Unexpander
  | `($_ $e) => do `([e| ref $(← hlArg e 1024)])
  | _ => throw ()

@[app_unexpander Lang.Expr.load]
def unexpandLoadE : Unexpander
  | `($_ $e) => do `([e| !$(← hlArg e 1024)])
  | _ => throw ()

@[app_unexpander Lang.Expr.store]
def unexpandStoreE : Unexpander
  | `($_ $e1 $e2) => do `([e| $(← hlArg e1 41) := $(← hlArg e2 40 true)])
  | _ => throw ()

@[app_unexpander Lang.Expr.faa]
def unexpandFaaE : Unexpander
  | `($_ $e1 $e2) => do `([e| FAA($(← toHl e1), $(← toHl e2))])
  | _ => throw ()

@[app_unexpander Lang.Expr.cas]
def unexpandCasE : Unexpander
  | `($_ $e1 $e2 $e3) => do `([e| CAS($(← toHl e1), $(← toHl e2), $(← toHl e3))])
  | _ => throw ()

@[app_unexpander Lang.Expr.fork]
def unexpandForkE : Unexpander
  | `($_ $e) => do `([e| fork $(← hlArg e 1024)])
  | _ => throw ()

@[app_unexpander Lang.Expr.pair]
def unexpandPairE : Unexpander
  | `($_ $e1 $e2) => do `([e| ($(← toHl e1), $(← toHl e2))])
  | _ => throw ()

@[app_unexpander Lang.Expr.fst]
def unexpandFstE : Unexpander
  | `($_ $e) => do `([e| fst $(← hlArg e 1024)])
  | _ => throw ()

@[app_unexpander Lang.Expr.snd]
def unexpandSndE : Unexpander
  | `($_ $e) => do `([e| snd $(← hlArg e 1024)])
  | _ => throw ()

@[app_unexpander Lang.Expr.inj1]
def unexpandInlE : Unexpander
  | `($_ $e) => do `([e| inl $(← hlArg e 1024)])
  | _ => throw ()

@[app_unexpander Lang.Expr.inj2]
def unexpandInrE : Unexpander
  | `($_ $e) => do `([e| inr $(← hlArg e 1024)])
  | _ => throw ()

@[app_unexpander Lang.Expr.case]
def unexpandCaseE : Unexpander
  | `($_ $e $x1 $e1 $x2 $e2) => do
    let es1 ← toSeq e1
    let es2 ← toSeq e2
    `([e| match $(← toHl e) with | inl $(← toHlBinder x1) -> $es1;*
      | inr $(← toHlBinder x2) -> $es2;*])
  | _ => throw ()

@[app_unexpander Binder.named]
def unexpandNamed : Unexpander
  | `($_ $x) => `($x)
  | _ => throw ()

end Unexpand

end LangNotation

end Indirection

/-! ## Separation logic

`open scoped SepNotation` -/

namespace SepNotation

scoped notation:67 l:68 " ↦ᵥ " v:68 => @Indirection.ptsto Indirection.Val _ _ _ _ l v

@[app_unexpander Indirection.ptsto]
def unexpandPtsto : Lean.PrettyPrinter.Unexpander
  | `($_ $l $v) => `($l ↦ᵥ $v)
  | _ => throw ()

end SepNotation

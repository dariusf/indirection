import Indirection.ProgramLogic.HeapLang.Rules
import Indirection.ProgramLogic.HoareDisplay

/-! # Notation -/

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

scoped prefix:max "!" => Lang.Expr.load
scoped prefix:max "#" => Lang.Expr.var
scoped infixl:70 " @ₑ " => Lang.Expr.app
scoped infixl:65 " +ₑ " => Lang.Expr.add
scoped infixl:66 " *ₑ " => Lang.Expr.mul

scoped infix:60 " ≤ₑ " => Lang.Expr.le

scoped infix:60 " ==ₑ " => Lang.Expr.eq
scoped infixr:40 " ← " => Lang.Expr.store
scoped prefix:max "refₑ " => Lang.Expr.ref
scoped notation:max "CASₑ " l:max ", " e1:max ", " e2:max => Lang.Expr.cas l e1 e2
scoped notation:max "FAAₑ " l:max ", " e:max => Lang.Expr.faa l e
scoped prefix:max "forkₑ " => Lang.Expr.fork
scoped notation:20 "μₑ " f:max x:max ", " e:20 => Lang.Expr.recf f x e
scoped notation:20 "λₑ " x:max ", " e:20 => Lang.Expr.recf Binder.anon x e
scoped notation:20 "μᵥ " f:max x:max ", " e:20 => Lang.Val.recv f x e
scoped notation:20 "λᵥ " x:max ", " e:20 => Lang.Val.recv Binder.anon x e
scoped notation:max "unitᵥ" => Lang.Val.unit
scoped notation:20 "ifz " e:21 " then " e1:21 " else " e2:20 =>
  Lang.Expr.ifz e e1 e2
scoped notation:30 "letₑ " x:max " := " e1:31 " in " e2:30 => Lang.Expr.letin x e1 e2
scoped notation:30 e1:31 " ;; " e2:30 => Lang.Expr.letin Binder.anon e1 e2
scoped notation:25 e1:26 " || " e2:25 => Lang.Expr.letin Binder.anon (Lang.Expr.fork e1) e2

scoped notation:max "⟨" e1 ", " e2 "⟩ₑ" => Lang.Expr.pair e1 e2
scoped notation:max "⟨" v1 ", " v2 "⟩ᵥ" => Lang.Val.pairv v1 v2
scoped prefix:max "fstₑ " => Lang.Expr.fst
scoped prefix:max "sndₑ " => Lang.Expr.snd
scoped prefix:max "inlₑ " => Lang.Expr.inj1
scoped prefix:max "inrₑ " => Lang.Expr.inj2
scoped prefix:max "inlᵥ " => Lang.Val.inj1
scoped prefix:max "inrᵥ " => Lang.Val.inj2
scoped notation:20 "caseₑ " e:21 " of " "inl " x1:max " ⇒ " e1:21 " | " "inr " x2:max " ⇒ " e2:20 =>
  Lang.Expr.case e x1 e1 x2 e2

@[app_unexpander Lang.Expr.val]
def unexpandValExpr : Lean.PrettyPrinter.Unexpander
  | `($_ $a) =>
    if a.raw.getKind == `coeNotation then `($a) else `(↑$a)
  | _ => throw ()

@[app_unexpander Binder.named]
def unexpandNamed : Lean.PrettyPrinter.Unexpander
  | `($_ $x) => `($x)
  | _ => throw ()

@[app_unexpander Lang.Val.int]
def unexpandIntV : Lean.PrettyPrinter.Unexpander
  | `($_ $n) => `(↑$n)
  | _ => throw ()

@[app_unexpander Lang.Val.loc]
def unexpandLocV : Lean.PrettyPrinter.Unexpander
  | `($_ $l) => `(↑$l)
  | _ => throw ()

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

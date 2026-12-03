import Indirection.ProgramLogic.HeapLang.Tactics

set_option pp.fieldNotation false

open scoped Classical
open scoped Indirection.LangNotation SepNotation

namespace Indirection
open Generic

example : [e| x + 1 * 2] = .add (.var "x") (.mul (.val (.int 1)) (.val (.int 2))) := rfl

example : [e| (x + 1) * 2] = .mul (.add (.var "x") (.val (.int 1))) (.val (.int 2)) := rfl

example : [e| ifz x ≤ y then x = y else x <= y] =
    .ifz (.le (.var "x") (.var "y")) (.eq (.var "x") (.var "y")) (.le (.var "x") (.var "y")) :=
  rfl

example : [e| fork (CAS(l, 0, 1)); FAA(l, 1)] =
    .letin .anon (.fork (.cas (.var "l") (.val (.int 0)) (.val (.int 1))))
      (.faa (.var "l") (.val (.int 1))) := rfl

example : [e| let b = x = y in b] = .letin "b" (.eq (.var "x") (.var "y")) (.var "b") := rfl

variable (l : Loc) (n : ℤ) (m : ℕ) (v : Val) (e : Expr) (b : Binder)

/-- info: [e| x + 1 * 2] : Lang.Expr -/
#guard_msgs in #check [e| x + 1 * 2]

/-- info: [e| (x + 1) * 2 + -3] : Lang.Expr -/
#guard_msgs in #check [e| (x + 1) * 2 + -3]

/-- info: [e| rec f x -> ifz x ≤ 0 then x = y else f x] : Lang.Expr -/
#guard_msgs in #check [e| rec f x -> ifz x <= 0 then x = y else f x]

/-- info: [e| let b = x = y in b] : Lang.Expr -/
#guard_msgs in #check [e| let b = x = y in b]

/-- info: [e| fork CAS(l, 0, 1); FAA(l, 1)] : Lang.Expr -/
#guard_msgs in #check [e| fork (CAS(l, 0, 1)); FAA(l, 1)]

/--
info: [e| r := (fun n -> n * k); fork (let x = 1 in x); 2 * (fun x -> x); y] : Lang.Expr
-/
#guard_msgs in
#check [e| r := (fun n -> n * k); fork (let x = 1 in x); 2 * (fun x -> x); y]

/-- info: [e| ~(Lang.Expr.var "fork") + ~(Lang.Expr.var "FAA")] : Lang.Expr -/
#guard_msgs in
#check [e| ~(Lang.Expr.var "fork") + ~(Lang.Expr.var "FAA")]

section

variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

/--
trace: l : Loc
n : ℤ
m : ℕ
v : Val
e : Expr
b : Binder
M : Type → Type
inst✝¹ : (P : Type) → RA (M P)
inst✝ : StdRA M
h : False
⊢ PRE l ↦ᵥ [v| fun x -> 0]
    POST v. ⌜v = ↑↑(Nat.factorial m)⌝
    CODE [e|
      ~l := ~[v| fun n ->
        ifz n then 1 else
          let m = n + -1 in
          let g = !~l in
          let k = g m in
          n * k];
      let g = !~l in
      g ~↑m]
-/
#guard_msgs in
example (h : False) :
    ⊢ {{l ↦ᵥ [v| fun x -> 0]}}
      [e|
        ~l := ~[v| fun n -> ifz n then 1 else
          let m = n + -1 in
          let g = !~l in
          let k = g m in
          n * k];
        let g = !~l in
        g ~(m : ℤ)]
      {{v. ⌜v = [v| ~(m.factorial : ℤ)]⌝}} := by
  trace_state
  exact h.elim

end

end Indirection

import Indirection.ProgramLogic.ML.Notation

set_option pp.fieldNotation false

namespace MLTest

open Indirection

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
  | assert : Expr → Expr
  | sub : Expr → Expr → Expr
  | swap : Expr → Expr → Expr
  | bind : Binder → Expr → Expr → Expr

inductive Val : Type
  | int : Int → Val
  | unit : Val
  | loc : Loc → Val
  | recv : Binder → Binder → Expr → Val
  | pairv : Val → Val → Val
  | inj1 : Val → Val
  | inj2 : Val → Val

end

namespace Notation

declare_ml_notation (expr := Expr) (val := Val)

end Notation

open scoped Notation

/-! ## Core productions -/

example : [e| f x y] = .app (.app (.var "f") (.var "x")) (.var "y") := rfl

example : [e| f !x (ref y)] =
    .app (.app (.var "f") (.load (.var "x"))) (.ref (.var "y")) := rfl

example : [e| x := 1; !x] =
    .letin .anon (.store (.var "x") (.val (.int 1))) (.load (.var "x")) := rfl

example : [e| let x = ref -1 in x := !x + 1; !x] =
    .letin "x" (.ref (.val (.int (-1))))
      (.letin .anon (.store (.var "x") (.add (.load (.var "x")) (.val (.int 1))))
        (.load (.var "x"))) := rfl

example : [e| rec f x -> f x] = .recf "f" "x" (.app (.var "f") (.var "x")) := rfl

example : [e| fun _ -> ()] = .recf .anon .anon (.val .unit) := rfl
example : [e| fun x _ y -> x] = [e| fun x -> fun _ -> fun y -> x] := rfl
example : [v| fun x y -> x] = [v| fun x -> fun y -> x] := rfl

example : [e| ifz x then CAS(l, 0, 1) else y] =
    .ifz (.var "x") (.cas (.var "l") (.val (.int 0)) (.val (.int 1))) (.var "y") := rfl

example : [e| (fst p, snd p)] = .pair (.fst (.var "p")) (.snd (.var "p")) := rfl

example : [e| match inl x with inl y -> y | inr z -> inr z] =
    .case (.inj1 (.var "x")) "y" (.var "y") "z" (.inj2 (.var "z")) := rfl

example (l : Loc) (n : Int) (v : Val) (e : Expr) : [e| ~l := ~n + ~v; ~e] =
    .letin .anon (.store (.val (.loc l)) (.add (.val (.int n)) (.val v))) e := rfl

example (b : Binder) (e : Expr) : [e| let ~b = 1 in ~e] = .letin b (.val (.int 1)) e := rfl

example (l : Loc) : [v| fun n -> !~l n] =
    .recv .anon "n" (.app (.load (.val (.loc l))) (.var "n")) := rfl

example (v : Val) : [v| (inl 1, (inr (), ~v))] =
    .pairv (.inj1 (.int 1)) (.pairv (.inj2 .unit) v) := rfl

variable (l : Loc) (n : Int) (m : Nat) (v : Val) (e : Expr) (b : Binder)

/-- info: [e| x + -3] : Expr -/
#guard_msgs in
#check [e| x + -3]

/-- info: [e| f !x (ref y) (g z)] : Expr -/
#guard_msgs in
#check [e| f !x (ref y) (g z)]

/-- info: [e| ref (ref x)] : Expr -/
#guard_msgs in
#check [e| ref (ref x)]

/-- info: [e| x := 1; !x] : Expr -/
#guard_msgs in
#check [e| x := 1; !x]

/-- info: [e| (x; y); z; w] : Expr -/
#guard_msgs in
#check [e| (x; y); z; w]

/--
info: [e|
    let x = ref 0 in
    x := !x + 1;
    let y = !x in
    y] : Expr
-/
#guard_msgs in
#check [e| let x = ref 0 in x := !x + 1; let y = !x in y]

/-- info: [e| (let x = 1 in x) + 1] : Expr -/
#guard_msgs in
#check [e| (let x = 1 in x) + 1]

/-- info: [e| 1 + (let x = 1 in x) + 1] : Expr -/
#guard_msgs in
#check [e| (1 + let x = 1 in x) + 1]

/-- info: [e| (fun x -> x) (fun _ -> ())] : Expr -/
#guard_msgs in
#check [e| (fun x -> x) (fun _ -> ())]

/-- info: [e| (let x = a in b); x := (fun y -> y); c] : Expr -/
#guard_msgs in
#check [e| (let x = a in b); x := (fun y -> y); c]

/-- info: [e| rec f x -> ifz x then CAS(x, 0, 1) else f x] : Expr -/
#guard_msgs in
#check [e| rec f x -> ifz x then CAS(x, 0, 1) else f x]

/-- info: [e| match inl (fst p, snd p) with | inl y -> y | inr z -> inr z] : Expr -/
#guard_msgs in
#check [e| match inl (fst p, snd p) with inl y -> y | inr z -> inr z]

/-- info: [e| ~l := ~n + ~v; ~e] : Expr -/
#guard_msgs in
#check [e| ~l := ~n + ~v; ~e]

/-- info: [e| let ~b = ~(n + 1) in ~e] : Expr -/
#guard_msgs in
#check [e| let ~b = ~(n + 1) in ~e]

/-- info: [e| ~[v| fun x -> x] 1] : Expr -/
#guard_msgs in
#check [e| ~[v| fun x -> x] 1]

/-- info: [v| rec f n -> !~l n] : Val -/
#guard_msgs in
#check [v| rec f n -> !~l n]

/-- info: [v| (inl 1, (inr (inl ()), ~v))] : Val -/
#guard_msgs in
#check [v| (inl 1, (inr (inl ()), ~v))]

/-- info: [v| inl (fun x -> x)] : Val -/
#guard_msgs in
#check [v| inl (fun x -> x)]

/-- info: [e| ~(Expr.var "fst") + 1] : Expr -/
#guard_msgs in
#check [e| ~(Expr.var "fst") + 1]

/-- info: ↑n : Val -/
#guard_msgs in
#check [v| ~n]

/-- info: ↑l : Expr -/
#guard_msgs in
#check [e| ~l]

/-- info: [e| ~[v| (1, ~l)]] : Expr -/
#guard_msgs in
#check [e| ~[v| (1, ~l)]]

/-- info: [e| ~↑(Nat.succ m) + ~(n + 1)] : Expr -/
#guard_msgs in
#check [e| ~(Nat.succ m : Int) + ~(n + 1)]

/-- info: ([mlb| x], "fst", Binder.anon) : Binder × Binder × Binder -/
#guard_msgs in
#check (Binder.named "x", Binder.named "fst", Binder.anon)

/--
info: [e|
    let r = ref ~[v| fun x -> 0] in
    r := (fun n ->
      ifz n then 1 else
        let m = n + -1 in
        let g = !r in
        let k = g m in
        n + k);
    ref (match inl (ifz r then 1 else 2) with
    | inl aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa -> bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
    | inr y -> y;
      z);
    (let x = 1 in x) + 1;
    let g = !r in
    g ~n] : Expr
-/
#guard_msgs in
#check [e|
  let r = ref ~[v| fun x -> 0] in
  r := (fun n -> ifz n then 1 else
    let m = n + -1 in
    let g = !r in
    let k = g m in
    n + k);
  ref (match inl (ifz r then 1 else 2) with
    | inl aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa -> bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
    | inr y -> y; z);
  (let x = 1 in x) + 1;
  let g = !r in
  g ~n]

/--
info: [v| fun g n ->
    ifz n then 1 else
      let m = n + -1 in
      let r = g m in
      let aaaaaaaaaaaaaaaaaaaaaaaa = bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb in
      n + r] : Val
-/
#guard_msgs in
#check [v| fun g n -> ifz n then 1 else
  let m = n + -1 in
  let r = g m in
  let aaaaaaaaaaaaaaaaaaaaaaaa = bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb in
  n + r]

/-! ## Extensions -/

namespace Notation

ml_syntax:70 ppAllowUngrouped &"assert" ppHardSpace e:ml:max => Expr.assert e
ml_syntax:66 e1:ml:66 ppHardSpace "/" ppHardSpace e2:ppDedent(ml:67) => Expr.sub e1 e2
ml_syntax:max ppAllowUngrouped &"SWAP" "(" e1:ml "," ppHardSpace e2:ml ")" => Expr.swap e2 e1
ml_syntax ppAllowUngrouped &"bind" ppHardSpace x:mlbinder ppHardSpace "<-" ppHardSpace e:ml
  ppHardSpace "in" ppHardSpace s:mlseq => Expr.bind x e s

end Notation

example : [e| assert (f x) / SWAP(a, b)] =
    .sub (.assert (.app (.var "f") (.var "x"))) (.swap (.var "b") (.var "a")) := rfl

example : [e| bind x <- !l in x; y] =
    .bind "x" (.load (.var "l")) (.letin .anon (.var "x") (.var "y")) := rfl

/-- info: [e| assert (f x) / SWAP(a, b)] : Expr -/
#guard_msgs in
#check [e| assert (f x) / SWAP(a, b)]

/-- info: [e| assert x y] : Expr -/
#guard_msgs in
#check [e| assert x y]

/-- info: [e| a / b / c] : Expr -/
#guard_msgs in
#check [e| a / b / c]

/-- info: [e| a / (b / c)] : Expr -/
#guard_msgs in
#check [e| a / (b / c)]

/-- info: [e| (a / b + (a + b)) / c] : Expr -/
#guard_msgs in
#check [e| (a / b + (a + b)) / c]

/-- info: [e| (bind x <- !l in x; y); z] : Expr -/
#guard_msgs in
#check [e| (bind x <- !l in x; y); z]

/-- info: [e| a / (bind _ <- a in b); c] : Expr -/
#guard_msgs in
#check [e| a / (bind _ <- a in b); c]

/-- info: [e| a + (bind x <- a in b); c] : Expr -/
#guard_msgs in
#check [e| a + (bind x <- a in b); c]

/-- info: [e| assert (bind x <- a in b); c] : Expr -/
#guard_msgs in
#check [e| (assert (bind x <- a in b)); c]

/-- info: [e| (bind ~b <- a in b) / c] : Expr -/
#guard_msgs in
#check [e| (bind ~b <- a in b) / c]

/-- info: [e| assert (bind x <- a in b)] : Expr -/
#guard_msgs in
#check [e| assert (bind x <- a in b)]

/-- info: [e| ~(Expr.var "assert") / ~(Expr.var "bind")] : Expr -/
#guard_msgs in
#check [e| ~(Expr.var "assert") / ~(Expr.var "bind")]

namespace Notation

/-- error: this argument needs a name -/
#guard_msgs in
ml_syntax &"bad" ml => Expr.assert e

/-- error: the constructor must be applied to each named argument exactly once -/
#guard_msgs in
ml_syntax &"bad" e:ml => Expr.sub e e

/-- error: expected an ml, mlseq or mlbinder argument -/
#guard_msgs in
ml_syntax &"bad" e:term => Expr.assert e

end Notation

end MLTest

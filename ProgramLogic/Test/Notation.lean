import Indirection.ProgramLogic.HeapLang.Tactics

set_option pp.fieldNotation false

open scoped Classical
open scoped Indirection.LangNotation SepNotation

namespace Indirection
open Generic

example : [e| x + 1 * 2] = .add (.var "x") (.mul (.val (.int 1)) (.val (.int 2))) := rfl

example : [e| (x + 1) * 2] = .mul (.add (.var "x") (.val (.int 1))) (.val (.int 2)) := rfl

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

example : [e| ifz x ≤ y then x = y else x <= y] =
    .ifz (.le (.var "x") (.var "y")) (.eq (.var "x") (.var "y")) (.le (.var "x") (.var "y")) :=
  rfl

example : [e| fork (CAS(l, 0, 1)); FAA(l, 1)] =
    .letin .anon (.fork (.cas (.var "l") (.val (.int 0)) (.val (.int 1))))
      (.faa (.var "l") (.val (.int 1))) := rfl

example : [e| (fst p, snd p)] = .pair (.fst (.var "p")) (.snd (.var "p")) := rfl

example : [e| match inl x with inl y -> y | inr z -> inr z] =
    .case (.inj1 (.var "x")) "y" (.var "y") "z" (.inj2 (.var "z")) := rfl

example (l : Loc) (n : ℤ) (v : Val) (e : Expr) : [e| ~l := ~n + ~v; ~e] =
    .letin .anon (.store (.val (.loc l)) (.add (.val (.int n)) (.val v))) e := rfl

example (b : Binder) (e : Expr) : [e| let ~b = 1 in ~e] = .letin b (.val (.int 1)) e := rfl

example (l : Loc) : [v| fun n -> !~l n] =
    .recv .anon "n" (.app (.load (.val (.loc l))) (.var "n")) := rfl

example (v : Val) : [v| (inl 1, (inr (), ~v))] =
    .pairv (.inj1 (.int 1)) (.pairv (.inj2 .unit) v) := rfl

variable (l : Loc) (n : ℤ) (m : ℕ) (v : Val) (e : Expr) (b : Binder)

/-- info: [e| x + 1 * 2] : Lang.Expr -/
#guard_msgs in #check [e| x + 1 * 2]

/-- info: [e| (x + 1) * 2 + -3] : Lang.Expr -/
#guard_msgs in #check [e| (x + 1) * 2 + -3]

/-- info: [e| f !x (ref y) (g z)] : Lang.Expr -/
#guard_msgs in #check [e| f !x (ref y) (g z)]

/-- info: [e| ref (ref x)] : Lang.Expr -/
#guard_msgs in #check [e| ref (ref x)]

/-- info: [e| x := 1; !x] : Lang.Expr -/
#guard_msgs in #check [e| x := 1; !x]

/-- info: [e| (x; y); z; w] : Lang.Expr -/
#guard_msgs in #check [e| (x; y); z; w]

/--
info: [e|
    let x = ref 0 in
    x := !x + 1;
    let y = !x in
    y] : Lang.Expr
-/
#guard_msgs in #check [e| let x = ref 0 in x := !x + 1; let y = !x in y]

/-- info: [e| (let x = 1 in x) + 1] : Lang.Expr -/
#guard_msgs in #check [e| (let x = 1 in x) + 1]

/-- info: [e| 1 + (let x = 1 in x) + 1] : Lang.Expr -/
#guard_msgs in #check [e| (1 + let x = 1 in x) + 1]

/-- info: [e| (fun x -> x) (fun _ -> ())] : Lang.Expr -/
#guard_msgs in #check [e| (fun x -> x) (fun _ -> ())]

/-- info: [e| rec f x -> ifz x ≤ 0 then x = y else f x] : Lang.Expr -/
#guard_msgs in #check [e| rec f x -> ifz x <= 0 then x = y else f x]

/-- info: [e| let b = x = y in b] : Lang.Expr -/
#guard_msgs in #check [e| let b = x = y in b]

example : [e| let b = x = y in b] = .letin "b" (.eq (.var "x") (.var "y")) (.var "b") := rfl

/-- info: [e| fork CAS(l, 0, 1); FAA(l, 1)] : Lang.Expr -/
#guard_msgs in #check [e| fork (CAS(l, 0, 1)); FAA(l, 1)]

/-- info: [e| match inl (fst p, snd p) with | inl y -> y | inr z -> inr z] : Lang.Expr -/
#guard_msgs in #check [e| match inl (fst p, snd p) with inl y -> y | inr z -> inr z]

/-- info: [e| ~l := ~n + ~v; ~e] : Lang.Expr -/
#guard_msgs in #check [e| ~l := ~n + ~v; ~e]

/-- info: [e| let ~b = ~(n + 1) in ~e] : Lang.Expr -/
#guard_msgs in #check [e| let ~b = ~(n + 1) in ~e]

/-- info: [e| ~[v| fun x -> x] 1] : Lang.Expr -/
#guard_msgs in #check [e| ~[v| fun x -> x] 1]

/-- info: [v| rec f n -> !~l n] : Lang.Val -/
#guard_msgs in #check [v| rec f n -> !~l n]

/-- info: [v| (inl 1, (inr (inl ()), ~v))] : Lang.Val -/
#guard_msgs in #check [v| (inl 1, (inr (inl ()), ~v))]

/-- info: [v| inl (fun x -> x)] : Lang.Val -/
#guard_msgs in #check [v| inl (fun x -> x)]

/-- info: [e| ~(Lang.Expr.var "fst") + 1] : Lang.Expr -/
#guard_msgs in #check [e| ~(Lang.Expr.var "fst") + 1]

/-- info: ↑n : Val -/
#guard_msgs in #check [v| ~n]

/-- info: ↑l : Expr -/
#guard_msgs in #check [e| ~l]

/-- info: ↑[v| (1, ~l)] : Expr -/
#guard_msgs in #check [e| ~[v| (1, ~l)]]

/-- info: [e| ~↑(Nat.factorial m) + ~(n + 1)] : Lang.Expr -/
#guard_msgs in #check [e| ~(m.factorial : ℤ) + ~(n + 1)]

/--
info: [e|
    let r = ref ~[v| fun x -> 0] in
    r := (fun n ->
      ifz n then 1 else
        let m = n + -1 in
        let g = !r in
        let k = g m in
        n * k);
    fork (match inl (ifz r then 1 else 2) with
    | inl aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa -> bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
    | inr y -> y;
      z);
    (let x = 1 in x) + 1;
    let g = !r in
    g ~n] : Lang.Expr
-/
#guard_msgs in
#check [e|
  let r = ref ~[v| fun x -> 0] in
  r := (fun n -> ifz n then 1 else
    let m = n + -1 in
    let g = !r in
    let k = g m in
    n * k);
  fork (match inl (ifz r then 1 else 2) with
    | inl aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa -> bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
    | inr y -> y; z);
  (let x = 1 in x) + 1;
  let g = !r in
  g ~n]

/--
info: [v| fun g ->
    fun n ->
      ifz n then 1 else
        let m = n + -1 in
        let r = g m in
        let aaaaaaaaaaaaaaaaaaaaaaaa = bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb in
        n * r] : Lang.Val
-/
#guard_msgs in
#check [v| fun g -> fun n -> ifz n then 1 else
  let m = n + -1 in
  let r = g m in
  let aaaaaaaaaaaaaaaaaaaaaaaa = bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb in
  n * r]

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
    (emp : HPred M) ⊢ {{l ↦ᵥ [v| fun x -> 0]}}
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

import Indirection.ProgramLogic.HeapLang.Rules
import Indirection.ProgramLogic.HeapLang.Rules
import Indirection.ProgramLogic.HeapLang.Tactics

set_option pp.fieldNotation false

open scoped Classical
open scoped SepLogic
open scoped Indirection.LangNotation SepNotation

/-! # Landin's knot: simple proof

The idea is to symbolically execute the program until we expose
the recursion through the heap, then proceed by induction on
the argument n. This works here as we are computing the factorial. -/

namespace Indirection
open Generic

section

variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

abbrev knotBody (l : Loc) : Expr :=
  ifz #"n" then 1 else
    (letₑ "m" := #"n" +ₑ (-1 : ℤ) in letₑ "g" := !l in letₑ "k" := #"g" @ₑ #"m" in #"n" *ₑ #"k")

theorem knot_call_spec (l : Loc) : ∀ m : ℕ,
    (emp : HPred M) ⊢ {{l ↦ᵥ (λᵥ "n", knotBody l)}}
    (↑(λᵥ "n", knotBody l) @ₑ ↑(m : ℤ))
    {{v. ⌜v = .int (m.factorial : ℕ)⌝ ∗ l ↦ᵥ (λᵥ "n", knotBody l)}} := by
  intro m
  induction m with
  | zero =>
    apply hoare_rec; norm_subst
    apply hoare_ifz_zero
    hoare_frame hoare_val; intro w; apply sepConj_pure_elim_l; intro rfl
    xsimpl
    simp
  | succ k ih =>
    apply hoare_rec; norm_subst
    apply hoare_ifz_nz (by omega)
    hoare_pure; rw [show k.succ + (-1 : ℤ) = k from by omega]; hoare_pure; norm_subst
    apply hoare_bind (h1 := hoare_load); intro w; norm_subst
    apply hoare_pure_sep_l; intro rfl
    apply hoare_bind (h1 := ih); intro w; norm_subst
    apply hoare_pure_sep_l; intro rfl
    hoare_pure
    rw [show ((k.succ : ℕ) : ℤ) * ((k.factorial : ℕ) : ℤ)
      = ((k.succ.factorial : ℕ) : ℤ) from by push_cast [Nat.factorial_succ]; ring]
    hoare_frame hoare_val; intro w
    apply sepConj_pure_elim_l; intro rfl
    xsimpl
    rfl

-- Allocate location, overwrite it with closure (which captures the location), then call what is at the location
def knotProg (n : ℕ) : Expr :=
  letₑ "r" := refₑ ↑(λᵥ "x", 0) in
  #"r" ← (λₑ "n", ifz #"n" then 1 else
    letₑ "m" := #"n" +ₑ (-1 : ℤ) in
    letₑ "g" := !(#"r") in
    letₑ "k" := #"g" @ₑ #"m" in
    #"n" *ₑ #"k") ;;
  letₑ "g" := !(#"r") in
  #"g" @ₑ ↑(n : ℤ)

theorem knot_spec (n : ℕ) :
    (emp : HPred M) ⊢ {{ emp }} (knotProg n) {{ v. prop (v = .int (n.factorial : ℕ)) }} := by
  rw [knotProg]
  apply hoare_bind
  case h1 => apply hoare_ref
  norm_subst; intro w
  apply hoare_ex; intro l
  apply hoare_pure_sep_l; intro rfl
  hoare_pure
  apply hoare_bind (h1 := hoare_store); intro w; norm_subst
  apply hoare_pure_sep_l; intro rfl
  apply hoare_bind (h1 := hoare_load); intro w; norm_subst
  apply hoare_pure_sep_l; intro rfl
  hoare_frame knot_call_spec l n
  . intro _; xsimpl

end

end Indirection

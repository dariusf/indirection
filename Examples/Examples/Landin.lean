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

def knotBody (l : Loc) : Expr :=
  ifz #0 then 1 else
    (#0 +ₑ (-1 : ℤ) ;; !l ;; #0 @ₑ #1 ;; #3 *ₑ #0)

theorem knot_call_spec (l : Loc) : ∀ m : ℕ,
    (emp : HPred M) ⊢ {{l ↦ᵥ λₑ (knotBody l)}}
    (↑(λₑ (knotBody l)) @ₑ ↑(m : ℤ))
    {{v. ⌜v = .int (m.factorial : ℕ)⌝ ∗ l ↦ᵥ λₑ (knotBody l)}} := by
  intro m
  induction m with
  | zero =>
    apply hoare_beta; norm_subst
    apply hoare_ifz_zero
    hoare_frame hoare_val; intro w; apply sepConj_pure_elim_l; intro rfl
    xsimpl
    simp
  | succ k ih =>
    apply hoare_beta; norm_subst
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
  refₑ ↑(λₑ 0) ;;
  #0 ← ↑(λₑ (ifz #0 then 1 else
    #0 +ₑ (-1 : ℤ);;
    !(#2);; -- the location; there's a bind and a closure arg in the way
    #0 @ₑ #1;;
    #3 *ₑ #0));; -- 3 is the closure argument
  !(#1);;
  #0 @ₑ ↑(n : ℤ)

theorem knot_spec (n : ℕ) :
    (emp : HPred M) ⊢ {{ emp }} (knotProg n) {{ v. prop (v = .int (n.factorial : ℕ)) }} := by
  rw [knotProg]
  apply hoare_bind
  case h1 => apply hoare_ref
  norm_subst; intro w
  apply hoare_ex; intro l
  apply hoare_pure_sep_l; intro rfl
  apply hoare_bind (h1 := hoare_store); intro w; norm_subst
  apply hoare_pure_sep_l; intro rfl
  apply hoare_bind (h1 := hoare_load); intro w; norm_subst
  apply hoare_pure_sep_l; intro rfl
  hoare_frame knot_call_spec l n
  . intro _; xsimpl

end

end Indirection

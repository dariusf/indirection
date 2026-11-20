import Indirection.ProgramLogic.HeapLang.Tactics

open scoped Classical
open scoped SepLogic

namespace Indirection
open Generic

universe u v

section AuthExample
variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

def authProg : Expr :=
  .letin (.ref (.val (.int 0)))
    (.letin (.ref (.val (.int 0)))
      (.letin (.fork (.store (.var 0) (.val (.int 1))))
        (.letin (.store (.var 2) (.val (.int 7)))
          (.load (.var 3)))))

theorem authProg_spec :
    (emp : HPred M) ⊢ hoare emp authProg
      (fun v => prop (v = .int 7)) := by
  apply hoare_bind (h1 := hoare_ref); intro v1
  apply hoare_ex; intro l1
  apply hoare_pure_sep_l; intro rfl; norm_subst
  apply hoare_bind
  case h1 => hoare_frame hoare_ref; intro v; rfl
  intro v2; grw [sepStar_ex_r]
  apply hoare_ex; intro l2; rw [SepLogic.star_assoc]
  apply hoare_pure_sep_l; intro rfl; rw [SepLogic.star_emp_r]
  apply hoare_fork_bind
  · grw [← hoare_post (fun _ => HPred.true_intro)]
    exact hoare_store
  norm_subst
  apply hoare_bind (h1 := hoare_store); intro v3
  apply hoare_pure_sep_l; intro rfl
  grw [← hoare_post (fun _ => sepConj_pure_elim_l (fun h => HPred.prop_intro h))]
  exact hoare_load

end AuthExample

end Indirection

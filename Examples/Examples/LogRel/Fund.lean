import Examples.LogRel.Rel
import Autosubst2.Asimpl
import Autosubst2.Notation

open scoped Classical
open scoped SepLogic
open Indirection
open Indirection.Generic hiding RawPredAt RawKnot Knot HPred
open Autosubst2
open Autosubst2.Notation

namespace LogRel

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M] [InG M TieF]

def G_rel {n} (γ1 γ2 : Idx n → CTm) : HPred M := ∀ₕ x. V_rel (γ1 x, γ2 x)

def E_rel_o {n} (e1 e2 : Tm n) : HPred M :=
  ∀ₕ γ1 γ2. (G_rel γ1 γ2 -∗ E_rel (subst γ1 e1) (subst γ2 e2))

def V_rel_o {n} (v1 v2 : Tm n) : HPred M :=
  ∀ₕ γ1 γ2. (G_rel γ1 γ2 -∗ V_rel (subst γ1 v1, subst γ2 v2))

omit [InG M TieF] in
theorem valid_sep {P Q : HPred M} (h1 : Trueₕ ⊢ P) (h2 : Trueₕ ⊢ Q) : Trueₕ ⊢ (P ∗ Q) :=
  entails_trans sepConj_emp_l_mpr (sepConj_mono h1 h2)

theorem persistent_G_rel {n} {γ1 γ2 : Idx n → CTm} : Persistent (G_rel (M := M) γ1 γ2) :=
  ⟨fun k hg x => persistent_V_rel.intro k (hg x), persistently_elim⟩

theorem G_rel_dup {n} {γ1 γ2 : Idx n → CTm} :
    G_rel (M := M) γ1 γ2 ⊢ (G_rel γ1 γ2 ∗ G_rel γ1 γ2) :=
  Persistent.dup persistent_G_rel

theorem E_rel_o_intro {X : HPred M} {n} {e1 e2 : Tm n}
    (h : ∀ γ1 γ2, (X ∗ G_rel γ1 γ2) ⊢ E_rel (subst γ1 e1) (subst γ2 e2)) :
    X ⊢ E_rel_o e1 e2 :=
  HPred.all_intro (fun γ1 => HPred.all_intro (fun γ2 => wand_intro_r (h γ1 γ2)))

theorem V_rel_o_intro {X : HPred M} {n} {v1 v2 : Tm n}
    (h : ∀ γ1 γ2, (X ∗ G_rel γ1 γ2) ⊢ V_rel (subst γ1 v1, subst γ2 v2)) :
    X ⊢ V_rel_o v1 v2 :=
  HPred.all_intro (fun γ1 => HPred.all_intro (fun γ2 => wand_intro_r (h γ1 γ2)))

theorem E_rel_o_elim {n} {e1 e2 : Tm n} {γ1 γ2 : Idx n → CTm} :
    (E_rel_o (M := M) e1 e2 ∗ G_rel γ1 γ2) ⊢ E_rel (subst γ1 e1) (subst γ2 e2) :=
  entails_trans
    (sepConj_mono_l (entails_trans (HPred.all_elim γ1) (HPred.all_elim γ2))) wand_elim_l

theorem V_rel_o_elim {n} {v1 v2 : Tm n} {γ1 γ2 : Idx n → CTm} :
    (V_rel_o (M := M) v1 v2 ∗ G_rel γ1 γ2) ⊢ V_rel (subst γ1 v1, subst γ2 v2) :=
  entails_trans
    (sepConj_mono_l (entails_trans (HPred.all_elim γ1) (HPred.all_elim γ2))) wand_elim_l

theorem G_rel_elimV {n} {γ1 γ2 : Idx n → CTm} {x : Idx n} :
    G_rel (M := M) γ1 γ2 ⊢ V_rel (γ1 x, γ2 x) := HPred.all_elim x

theorem G_rel_cons {n} {γ1 γ2 : Idx n → CTm} {u1 u2 : CTm} :
    (V_rel (M := M) (u1, u2) ∗ G_rel γ1 γ2) ⊢ G_rel (u1 .: γ1) (u2 .: γ2) := by
  intro k hk x
  cases x with
  | none => exact sep_weaken_r k hk
  | some m => exact sep_weaken_l k hk m

theorem compat_var {n} (x : Idx n) : Trueₕ ⊢ V_rel_o (M := M) (.var x) (.var x) :=
  V_rel_o_intro (fun _ _ => entails_trans sep_weaken_l G_rel_elimV)

theorem compat_val {n} {v1 v2 : Tm n} : V_rel_o (M := M) v1 v2 ⊢ E_rel_o v1 v2 :=
  E_rel_o_intro (fun _ _ => entails_trans V_rel_o_elim compat_val_closed)

theorem compat_ectx_app2 {v1 v2 : CTm} {E1 E2 : Ectx}
    {hva : IsValue v1} {hvb : IsValue v2} :
    (V_rel (M := M) (v1, v2) ∗ K_rel E1 E2) ⊢
      K_rel (Ectx.app2 v1 hva E1) (Ectx.app2 v2 hvb E2) := by
  refine K_rel_intro (fun u1 u2 h1 h2 => ?_)
  refine entails_trans (sepConj_mono_l (entails_of_eq
    (show ((V_rel (M := M) (v1, v2) ∗ K_rel E1 E2) ∗ V_rel (u1, u2)) =
      ((V_rel (M := M) (v1, v2) ∗ V_rel (u1, u2)) ∗ K_rel E1 E2) from by sep_ac))) ?_
  exact entails_trans (sepConj_mono_l (sepConj_mono_l compat_app_closed_val)) E_rel_elimO

theorem compat_ectx_app1 {E1 E2 : Ectx} {e1 e2 : CTm} :
    (K_rel (M := M) E1 E2 ∗ E_rel e1 e2) ⊢ K_rel (Ectx.app1 E1 e1) (Ectx.app1 E2 e2) := by
  refine K_rel_intro (fun v1 v2 h1 h2 => ?_)
  intro k hk
  obtain ⟨hval1, hval2⟩ := V_rel_isValue (sep_weaken_l k (sep_weaken_r k hk))
  refine entails_trans (sepConj_mono_l (entails_of_eq
    (show ((K_rel (M := M) E1 E2 ∗ E_rel e1 e2) ∗ V_rel (v1, v2)) =
      (E_rel (M := M) e1 e2 ∗ (V_rel (v1, v2) ∗ K_rel E1 E2)) from by sep_ac))) ?_ k hk
  exact entails_trans (sepConj_mono_l (sepConj_mono_r
    (compat_ectx_app2 (hva := hval1) (hvb := hval2)))) E_rel_elimO

theorem compat_app_closed {e1 e2 e1' e2' : CTm} :
    (E_rel (M := M) e1 e2 ∗ E_rel e1' e2') ⊢ E_rel (.app e1 e1') (.app e2 e2') := by
  refine E_rel_intro (fun E1 E2 h1 h2 => ?_)
  refine entails_trans (sepConj_mono_l (entails_of_eq
    (show ((E_rel (M := M) e1 e2 ∗ E_rel e1' e2') ∗ K_rel E1 E2) =
      (E_rel (M := M) e1 e2 ∗ (K_rel E1 E2 ∗ E_rel e1' e2')) from by sep_ac))) ?_
  exact entails_trans (sepConj_mono_l (sepConj_mono_r compat_ectx_app1)) E_rel_elimO

theorem compat_app {n} {e1 e2 e1' e2' : Tm n} :
    (E_rel_o (M := M) e1 e2 ∗ E_rel_o e1' e2') ⊢ E_rel_o (.app e1 e1') (.app e2 e2') := by
  refine E_rel_o_intro (fun γ1 γ2 => ?_)
  refine entails_trans (sepConj_mono_r G_rel_dup) ?_
  refine entails_trans (entails_of_eq
    (show ((E_rel_o (M := M) e1 e2 ∗ E_rel_o e1' e2') ∗ (G_rel γ1 γ2 ∗ G_rel γ1 γ2)) =
      ((E_rel_o (M := M) e1 e2 ∗ G_rel γ1 γ2) ∗ (E_rel_o e1' e2' ∗ G_rel γ1 γ2))
        from by sep_ac)) ?_
  exact entails_trans (sepConj_mono E_rel_o_elim E_rel_o_elim) compat_app_closed

theorem compat_lam {n} {e1 e2 : Tm (n + 1)}
    (He : Trueₕ ⊢ E_rel_o (M := M) e1 e2) :
    Trueₕ ⊢ V_rel_o (M := M) (.lam e1) (.lam e2) := by
  refine V_rel_o_intro (fun γ1 γ2 => ?_)
  refine entails_trans sep_weaken_l ?_
  show G_rel (M := M) γ1 γ2 ⊢ V_rel (Tm.lam (subst (up γ1) e1), Tm.lam (subst (up γ2) e2))
  refine entails_trans persistent_G_rel.intro
    (entails_trans (persistently_mono ?_) (fun _ hb => V_rel_intro_lam hb))
  refine HPred.all_intro (fun u1 => HPred.all_intro (fun u2 => HPred.impl_intro_r ?_))
  intro k hk
  obtain ⟨hg, hu1, hu2⟩ := hk
  have hfuse1 : subst0 (subst (up γ1) e1) u1 = subst (u1 .: γ1) e1 := by asimpl
  have hfuse2 : subst0 (subst (up γ2) e2) u2 = subst (u2 .: γ2) e2 := by asimpl
  have step1 : ∀ h0 : Heap,
      contextual_step (h0, .app (.lam (subst (up γ1) e1)) u1) (h0, subst (u1 .: γ1) e1) :=
    fun _ => hfuse1 ▸ ⟨Ectx.hole, _, _, base_step.beta hu1, rfl, rfl⟩
  have step2 : ∀ h0 : Heap,
      contextual_step (h0, .app (.lam (subst (up γ2) e2)) u2) (h0, subst (u2 .: γ2) e2) :=
    fun _ => hfuse2 ▸ ⟨Ectx.hole, _, _, base_step.beta hu2, rfl, rfl⟩
  have key : G_rel (M := M) γ1 γ2 ⊢
      ((▷ V_rel (M := M) (u1, u2)) -∗
        Rpre V_rel (.app (.lam (subst (up γ1) e1)) u1)
          (.app (.lam (subst (up γ2) e2)) u2)) := by
    refine wand_intro_r (entails_trans ?_ (R_rel_red_both step1 step2))
    refine entails_trans (sepConj_mono_l HPred.later_intro) ?_
    refine entails_trans later_sepConj_mpr (HPred.later_mono ?_)
    refine entails_trans sepConj_comm_mp (entails_trans G_rel_cons ?_)
    exact entails_trans (entails_trans sepConj_emp_l_mpr (sepConj_mono_l He)) E_rel_o_elim
  exact key k hg

end LogRel

import Examples.LogRel.Fund

open scoped Classical
open scoped SepLogic
open Indirection
open Indirection.Generic hiding RawPredAt RawKnot Knot HPred
open Autosubst2
open Autosubst2.Notation

namespace LogRel

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M] [InG M TieF]

theorem V_rel_unit : Trueₕ ⊢ V_rel (M := M) (unit, unit) := by
  refine entails_trans persistently_emp
    (entails_trans (persistently_mono ?_) (fun _ hb => V_rel_intro_lam hb))
  refine HPred.all_intro (fun u1 => HPred.all_intro (fun u2 => HPred.impl_intro_r ?_))
  intro k hk
  obtain ⟨_, hu1, hu2⟩ := hk
  have hfuse1 : subst0 (Tm.var var_zero) u1 = u1 := by asimpl
  have hfuse2 : subst0 (Tm.var var_zero) u2 = u2 := by asimpl
  have step1 : ∀ h0 : Heap, contextual_step (h0, .app unit u1) (h0, u1) :=
    fun _ => hfuse1 ▸ ⟨Ectx.hole, _, _, base_step.beta hu1, rfl, rfl⟩
  have step2 : ∀ h0 : Heap, contextual_step (h0, .app unit u2) (h0, u2) :=
    fun _ => hfuse2 ▸ ⟨Ectx.hole, _, _, base_step.beta hu2, rfl, rfl⟩
  have key : Trueₕ ⊢
      ((▷ V_rel (M := M) (u1, u2)) -∗ Rpre V_rel (.app unit u1) (.app unit u2)) := by
    refine wand_intro_r (entails_trans ?_ (R_rel_red_both step1 step2))
    exact entails_trans sep_weaken_l (HPred.later_mono compat_val_closed)
  exact key k trivial

theorem heap_sat_tied_elim {R : CTm × CTm → HPred M} {h1 h2 : Heap} {l1 l2 : Loc}
    {k : Knot M}
    (hh : heap_sat_gen R h1 h2 k)
    (ht : tied l1 l2 k) :
    ∃ T, tieWF T h1 h2 ∧ tiedIn T l1 l2 ∧ cellsOf R T h1 h2 k := by
  obtain ⟨T, hwf, hs⟩ := hh
  have hsep : ((tieAuth (M := M) T ∗ cellsOf R T h1 h2) ∗ tied l1 l2) k :=
    Persistent.and_sep persistent_tied k ⟨hs, ht⟩
  have hperm : ((tieAuth (M := M) T ∗ cellsOf R T h1 h2) ∗ tied l1 l2) =
      ((tieAuth (M := M) T ∗ tied l1 l2) ∗ cellsOf R T h1 h2) := by sep_ac
  exact ⟨T, hwf, tied_agree (entails_of_eq hperm k hsep), sep_weaken_l k hs⟩

theorem contextual_step_plug {h h' : Heap} {a b : CTm} (E : Ectx)
    (hb : base_step (h, a) (h', b)) :
    contextual_step (h, plug E a) (h', plug E b) :=
  ⟨E, a, b, hb, rfl, rfl⟩

theorem deref_nonloc_plug_stuck {E : Ectx} {v : CTm} {h : Heap}
    (hv : IsValue v)
    (hnl : ∀ l, v ≠ .loc l) :
    (¬ IsValue (plug E (Tm.deref v))) ∧
      (∀ c', ¬ contextual_step (h, plug E (Tm.deref v)) c') := by
  have hpr : potential_redex (Tm.deref v) := .deref _ hv
  refine ⟨?_, ?_⟩
  · intro hval
    have hE := plug_val hval; subst hE
    simp only [plug] at hval
    exact (IsValue_deref _) hval
  · rintro ⟨h', e'⟩ ⟨E0, r, r', hbase, heq1, heq2⟩
    have hpr' : potential_redex r := base_step_potential_redex hbase
    obtain ⟨_, hr⟩ := unique_decomposition hpr hpr' heq1
    subst hr
    cases hbase with | deref _ => exact (hnl _) rfl

theorem deref_absent_plug_stuck {E : Ectx} {l : Loc} {h : Heap}
    (habs : ¬ live h l) :
    (¬ IsValue (plug E (Tm.deref (.loc l)))) ∧
      (∀ c', ¬ contextual_step (h, plug E (Tm.deref (.loc l))) c') := by
  have hpr : potential_redex (Tm.deref (.loc l)) := .deref _ (by simp)
  refine ⟨?_, ?_⟩
  · intro hval
    have hE := plug_val hval; subst hE
    simp only [plug] at hval
    exact (IsValue_deref _) hval
  · rintro ⟨h', e'⟩ ⟨E0, r, r', hbase, heq1, heq2⟩
    have hpr' : potential_redex r := base_step_potential_redex hbase
    obtain ⟨_, hr⟩ := unique_decomposition hpr hpr' heq1
    subst hr
    cases hbase with
    | deref hread => exact habs ⟨_, hread⟩

theorem free_absent_plug_stuck {E : Ectx} {l : Loc} {h : Heap}
    (habs : ¬ live h l) :
    (¬ IsValue (plug E (Tm.free (.loc l)))) ∧
      (∀ c', ¬ contextual_step (h, plug E (Tm.free (.loc l))) c') := by
  have hpr : potential_redex (Tm.free (.loc l)) := .free _ (by simp)
  refine ⟨?_, ?_⟩
  · intro hval
    have hE := plug_val hval; subst hE
    simp only [plug] at hval
    exact (IsValue_free _) hval
  · rintro ⟨h', e'⟩ ⟨E0, r, r', hbase, heq1, heq2⟩
    have hpr' : potential_redex r := base_step_potential_redex hbase
    obtain ⟨_, hr⟩ := unique_decomposition hpr hpr' heq1
    subst hr
    cases hbase with | free hlive => exact habs hlive

theorem update_nonloc_plug_stuck {E : Ectx} {v w : CTm} {h : Heap}
    (hv : IsValue v)
    (hw : IsValue w)
    (hnl : ∀ l, v ≠ .loc l) :
    (¬ IsValue (plug E (Tm.update v w))) ∧
      (∀ c', ¬ contextual_step (h, plug E (Tm.update v w)) c') := by
  have hpr : potential_redex (Tm.update v w) := .update _ _ hv hw
  refine ⟨?_, ?_⟩
  · intro hval
    have hE := plug_val hval; subst hE
    simp only [plug] at hval
    exact (IsValue_update _ _) hval
  · rintro ⟨h', e'⟩ ⟨E0, r, r', hbase, heq1, heq2⟩
    have hpr' : potential_redex r := base_step_potential_redex hbase
    obtain ⟨_, hr⟩ := unique_decomposition hpr hpr' heq1
    subst hr
    cases hbase with | update _ _ => exact (hnl _) rfl

theorem update_absent_plug_stuck {E : Ectx} {l : Loc} {w : CTm} {h : Heap}
    (hw : IsValue w)
    (habs : ¬ live h l) :
    (¬ IsValue (plug E (Tm.update (.loc l) w))) ∧
      (∀ c', ¬ contextual_step (h, plug E (Tm.update (.loc l) w)) c') := by
  have hpr : potential_redex (Tm.update (.loc l) w) := .update _ _ (by simp) hw
  refine ⟨?_, ?_⟩
  · intro hval
    have hE := plug_val hval; subst hE
    simp only [plug] at hval
    exact (IsValue_update _ _) hval
  · rintro ⟨h', e'⟩ ⟨E0, r, r', hbase, heq1, heq2⟩
    have hpr' : potential_redex r := base_step_potential_redex hbase
    obtain ⟨_, hr⟩ := unique_decomposition hpr hpr' heq1
    subst hr
    cases hbase with | update hlive _ => exact habs hlive

theorem free_nonloc_plug_stuck {E : Ectx} {v : CTm} {h : Heap}
    (hv : IsValue v)
    (hnl : ∀ l, v ≠ .loc l) :
    (¬ IsValue (plug E (Tm.free v))) ∧
      (∀ c', ¬ contextual_step (h, plug E (Tm.free v)) c') := by
  have hpr : potential_redex (Tm.free v) := .free _ hv
  refine ⟨?_, ?_⟩
  · intro hval
    have hE := plug_val hval; subst hE
    simp only [plug] at hval
    exact (IsValue_free _) hval
  · rintro ⟨h', e'⟩ ⟨E0, r, r', hbase, heq1, heq2⟩
    have hpr' : potential_redex r := base_step_potential_redex hbase
    obtain ⟨_, hr⟩ := unique_decomposition hpr hpr' heq1
    subst hr
    cases hbase with | free _ => exact (hnl _) rfl

theorem compat_ectx_deref {E1 E2 : Ectx} :
    K_rel (M := M) E1 E2 ⊢ K_rel (Ectx.derefE E1) (Ectx.derefE E2) := by
  refine K_rel_intro (fun v1 v2 h1 h2 => ?_)
  intro k hk
  have hv : V_rel (M := M) (v1, v2) k := sep_weaken_l k (sep_weaken_r k hk)
  have hheap : heap_sat_gen (M := M) V_rel h1 h2 k := sep_weaken_l k hk
  show O_rel (h1, plug E1 (.deref v1)) (h2, plug E2 (.deref v2)) k
  rcases V_rel_shape hv with ⟨a1, a2, ha1, ha2⟩ | ⟨l1, l2, hl1, hl2⟩
  · subst ha1 ha2
    obtain ⟨hnv1, hns1⟩ :=
      deref_nonloc_plug_stuck (E := E1) (h := h1) (IsValue_lam a1) (by simp)
    obtain ⟨hnv2, hns2⟩ :=
      deref_nonloc_plug_stuck (E := E2) (h := h2) (IsValue_lam a2) (by simp)
    exact (O_rel_stuck hnv1 hns1 hnv2 hns2) k trivial
  · subst hl1 hl2
    have htie : tied (M := M) l1 l2 k := V_rel_loc_iff.mp hv
    obtain ⟨T, hwf, ht, hcells⟩ := heap_sat_tied_elim hheap htie
    by_cases hin1 : live h1 l1
    case neg =>
      have hin2 : ¬ live h2 l2 := fun hm => hin1 ((hwf.2.2 l1 l2 ht).mpr hm)
      obtain ⟨hnv1, hns1⟩ := deref_absent_plug_stuck (E := E1) hin1
      obtain ⟨hnv2, hns2⟩ := deref_absent_plug_stuck (E := E2) hin2
      exact (O_rel_stuck hnv1 hns1 hnv2 hns2) k trivial
    have hin2 : live h2 l2 := (hwf.2.2 l1 l2 ht).mp hin1
    obtain ⟨w1, hr1⟩ := hin1
    obtain ⟨w2, hr2⟩ := hin2
    have hlater : (▷ V_rel (M := M) (w1, w2)) k := cellsOf_elim hcells ht hr1 hr2
    have hKh : (K_rel (M := M) E1 E2 ∗ heap_sat_gen V_rel h1 h2) k :=
      entails_trans (sepConj_mono_l sep_weaken_r) entails_refl k hk
    refine O_rel_red_both (contextual_step_plug E1 (base_step.deref hr1))
      (contextual_step_plug E2 (base_step.deref hr2)) ?_
    intro w hlt
    have hfw : necR_ext k w := necR_ext_of_necR (Plus.toStar hlt)
    refine entails_trans (Persistent.and_sep persistent_V_rel) (entails_trans
      (entails_of_eq (show ((K_rel (M := M) E1 E2 ∗ heap_sat_gen V_rel h1 h2) ∗
          V_rel (M := M) (w1, w2)) =
        ((K_rel (M := M) E1 E2 ∗ V_rel (w1, w2)) ∗ heap_sat_gen V_rel h1 h2) from by sep_ac))
      K_rel_elimO) w
      ⟨hpred_mono (K_rel (M := M) E1 E2 ∗ heap_sat_gen V_rel h1 h2) hfw hKh, hlater w hlt⟩

theorem compat_deref {n} {e1 e2 : Tm n} :
    E_rel_o (M := M) e1 e2 ⊢ E_rel_o (.deref e1) (.deref e2) := by
  refine E_rel_o_intro (fun γ1 γ2 => ?_)
  refine entails_trans E_rel_o_elim (E_rel_intro (fun E1 E2 h1 h2 => ?_))
  exact entails_trans (sepConj_mono_l (sepConj_mono_r compat_ectx_deref)) E_rel_elimO

theorem compat_ectx_free {E1 E2 : Ectx} :
    K_rel (M := M) E1 E2 ⊢ K_rel (Ectx.freeE E1) (Ectx.freeE E2) := by
  refine K_rel_intro (fun v1 v2 h1 h2 => ?_)
  intro k hk
  have hv : V_rel (M := M) (v1, v2) k := sep_weaken_l k (sep_weaken_r k hk)
  have hheap : heap_sat_gen (M := M) V_rel h1 h2 k := sep_weaken_l k hk
  show O_rel (h1, plug E1 (.free v1)) (h2, plug E2 (.free v2)) k
  rcases V_rel_shape hv with ⟨a1, a2, ha1, ha2⟩ | ⟨l1, l2, hl1, hl2⟩
  · subst ha1 ha2
    obtain ⟨hnv1, hns1⟩ :=
      free_nonloc_plug_stuck (E := E1) (h := h1) (IsValue_lam a1) (by simp)
    obtain ⟨hnv2, hns2⟩ :=
      free_nonloc_plug_stuck (E := E2) (h := h2) (IsValue_lam a2) (by simp)
    exact (O_rel_stuck hnv1 hns1 hnv2 hns2) k trivial
  · subst hl1 hl2
    have htie : tied (M := M) l1 l2 k := V_rel_loc_iff.mp hv
    obtain ⟨T, hwf, ht, hcells⟩ := heap_sat_tied_elim hheap htie
    by_cases hin1 : live h1 l1
    case neg =>
      have hin2 : ¬ live h2 l2 := fun hm => hin1 ((hwf.2.2 l1 l2 ht).mpr hm)
      obtain ⟨hnv1, hns1⟩ := free_absent_plug_stuck (E := E1) hin1
      obtain ⟨hnv2, hns2⟩ := free_absent_plug_stuck (E := E2) hin2
      exact (O_rel_stuck hnv1 hns1 hnv2 hns2) k trivial
    have hin2 : live h2 l2 := (hwf.2.2 l1 l2 ht).mp hin1
    have hKh : (K_rel (M := M) E1 E2 ∗ heap_sat_gen V_rel h1 h2) k :=
      entails_trans (sepConj_mono_l sep_weaken_r) entails_refl k hk
    refine O_rel_red_both (contextual_step_plug E1 (base_step.free hin1))
      (contextual_step_plug E2 (base_step.free hin2)) ?_
    intro w hlt
    have hfw : necR_ext k w := necR_ext_of_necR (Plus.toStar hlt)
    refine entails_trans (Persistent.and_sep persistent_tied) (entails_trans
      (entails_of_eq (show ((K_rel (M := M) E1 E2 ∗ heap_sat_gen V_rel h1 h2) ∗ tied l1 l2) =
        (K_rel (M := M) E1 E2 ∗ (heap_sat_gen V_rel h1 h2 ∗ tied l1 l2)) from by sep_ac))
      ?_) w ⟨hpred_mono (K_rel (M := M) E1 E2 ∗ heap_sat_gen V_rel h1 h2) hfw hKh,
        hpred_mono (tied (M := M) l1 l2) hfw htie⟩
    refine entails_trans (sepConj_mono_r heap_sat_free) ?_
    refine entails_trans (sepConj_mono_l
      (entails_trans sepConj_emp_l_mpr (sepConj_mono_l V_rel_unit))) ?_
    exact entails_trans (entails_of_eq
      (show ((V_rel (M := M) (unit, unit) ∗ K_rel E1 E2) ∗
          heap_sat_gen (M := M) V_rel (h1.insert l1 none) (h2.insert l2 none)) =
        ((K_rel (M := M) E1 E2 ∗ V_rel (unit, unit)) ∗
          heap_sat_gen V_rel (h1.insert l1 none) (h2.insert l2 none))
          from by sep_ac)) K_rel_elimO

theorem compat_free {n} {e1 e2 : Tm n} :
    E_rel_o (M := M) e1 e2 ⊢ E_rel_o (.free e1) (.free e2) := by
  refine E_rel_o_intro (fun γ1 γ2 => ?_)
  refine entails_trans E_rel_o_elim (E_rel_intro (fun E1 E2 h1 h2 => ?_))
  exact entails_trans (sepConj_mono_l (sepConj_mono_r compat_ectx_free)) E_rel_elimO

theorem compat_ectx_update2 {E1 E2 : Ectx} {w1 w2 : CTm}
    {hvw1 : IsValue w1} {hvw2 : IsValue w2} :
    (V_rel (M := M) (w1, w2) ∗ K_rel E1 E2) ⊢
      K_rel (Ectx.update2 w1 hvw1 E1) (Ectx.update2 w2 hvw2 E2) := by
  refine K_rel_intro (fun v1 v2 hh1 hh2 => ?_)
  intro k hk
  have hw : V_rel (M := M) (w1, w2) k :=
    sep_weaken_r k (sep_weaken_r k (sep_weaken_r k hk))
  have hv : V_rel (M := M) (v1, v2) k := sep_weaken_l k (sep_weaken_r k hk)
  have hheap : heap_sat_gen (M := M) V_rel hh1 hh2 k := sep_weaken_l k hk
  obtain ⟨hval1, hval2⟩ := V_rel_isValue hv
  show O_rel (hh1, plug E1 (.update w1 v1)) (hh2, plug E2 (.update w2 v2)) k
  rcases V_rel_shape hw with ⟨a1, a2, ha1, ha2⟩ | ⟨l1, l2, hl1, hl2⟩
  · subst ha1 ha2
    obtain ⟨hnv1, hns1⟩ := update_nonloc_plug_stuck (E := E1) (w := v1) (h := hh1)
      (IsValue_lam a1) hval1 (by simp)
    obtain ⟨hnv2, hns2⟩ := update_nonloc_plug_stuck (E := E2) (w := v2) (h := hh2)
      (IsValue_lam a2) hval2 (by simp)
    exact (O_rel_stuck hnv1 hns1 hnv2 hns2) k trivial
  · subst hl1 hl2
    have htie : tied (M := M) l1 l2 k := V_rel_loc_iff.mp hw
    obtain ⟨T, hwf, ht, hcells⟩ := heap_sat_tied_elim hheap htie
    by_cases hin1 : live hh1 l1
    case neg =>
      have hin2 : ¬ live hh2 l2 := fun hm => hin1 ((hwf.2.2 l1 l2 ht).mpr hm)
      obtain ⟨hnv1, hns1⟩ := update_absent_plug_stuck (E := E1) hval1 hin1
      obtain ⟨hnv2, hns2⟩ := update_absent_plug_stuck (E := E2) hval2 hin2
      exact (O_rel_stuck hnv1 hns1 hnv2 hns2) k trivial
    have hin2 : live hh2 l2 := (hwf.2.2 l1 l2 ht).mp hin1
    have hKh : (K_rel (M := M) E1 E2 ∗ heap_sat_gen V_rel hh1 hh2) k :=
      entails_trans (sepConj_mono_l (entails_trans sep_weaken_r sep_weaken_l))
        entails_refl k hk
    refine O_rel_red_both (contextual_step_plug E1 (base_step.update hin1 hval1))
      (contextual_step_plug E2 (base_step.update hin2 hval2)) ?_
    intro w hlt
    have hfw : necR_ext k w := necR_ext_of_necR (Plus.toStar hlt)
    have hbase : ((K_rel (M := M) E1 E2 ∗ heap_sat_gen V_rel hh1 hh2) ∗ tied l1 l2) w :=
      Persistent.and_sep persistent_tied w
        ⟨hpred_mono (K_rel (M := M) E1 E2 ∗ heap_sat_gen V_rel hh1 hh2) hfw hKh,
          hpred_mono (tied (M := M) l1 l2) hfw htie⟩
    refine entails_trans (Persistent.and_sep persistent_V_rel) (entails_trans
      (entails_of_eq (show (((K_rel (M := M) E1 E2 ∗ heap_sat_gen V_rel hh1 hh2) ∗
          tied l1 l2) ∗ V_rel (M := M) (v1, v2)) =
        (K_rel (M := M) E1 E2 ∗ (heap_sat_gen V_rel hh1 hh2 ∗
          (tied l1 l2 ∗ V_rel (v1, v2)))) from by sep_ac)) ?_) w
      ⟨hbase, hpred_mono (V_rel (M := M) (v1, v2)) hfw hv⟩
    refine entails_trans (sepConj_mono_r (sepConj_mono_r
      (sepConj_mono_r HPred.later_intro))) ?_
    refine entails_trans (sepConj_mono_r heap_sat_update) ?_
    refine entails_trans (sepConj_mono_l
      (entails_trans sepConj_emp_l_mpr (sepConj_mono_l V_rel_unit))) ?_
    exact entails_trans (entails_of_eq
      (show ((V_rel (M := M) (unit, unit) ∗ K_rel E1 E2) ∗
          heap_sat_gen (M := M) V_rel (hh1.insert l1 (some v1))
            (hh2.insert l2 (some v2))) =
        ((K_rel (M := M) E1 E2 ∗ V_rel (unit, unit)) ∗
          heap_sat_gen V_rel (hh1.insert l1 (some v1)) (hh2.insert l2 (some v2)))
          from by sep_ac)) K_rel_elimO

theorem compat_ectx_update1 {E1 E2 : Ectx} {e1' e2' : CTm} :
    (K_rel (M := M) E1 E2 ∗ E_rel e1' e2') ⊢
      K_rel (Ectx.update1 E1 e1') (Ectx.update1 E2 e2') := by
  refine K_rel_intro (fun v1 v2 hh1 hh2 => ?_)
  intro k hk
  obtain ⟨hval1, hval2⟩ := V_rel_isValue (sep_weaken_l k (sep_weaken_r k hk))
  refine entails_trans (sepConj_mono_l (entails_of_eq
    (show ((K_rel (M := M) E1 E2 ∗ E_rel e1' e2') ∗ V_rel (M := M) (v1, v2)) =
      (E_rel (M := M) e1' e2' ∗ (V_rel (v1, v2) ∗ K_rel E1 E2)) from by sep_ac))) ?_ k hk
  exact entails_trans (sepConj_mono_l (sepConj_mono_r
    (compat_ectx_update2 (hvw1 := hval1) (hvw2 := hval2)))) E_rel_elimO

theorem compat_update {n} {e1 e2 e1' e2' : Tm n} :
    (E_rel_o (M := M) e1 e2 ∗ E_rel_o e1' e2') ⊢
      E_rel_o (.update e1 e1') (.update e2 e2') := by
  refine E_rel_o_intro (fun γ1 γ2 => ?_)
  refine entails_trans (sepConj_mono_r G_rel_dup) ?_
  refine entails_trans (entails_of_eq
    (show ((E_rel_o (M := M) e1 e2 ∗ E_rel_o e1' e2') ∗ (G_rel γ1 γ2 ∗ G_rel γ1 γ2)) =
      ((E_rel_o (M := M) e1 e2 ∗ G_rel γ1 γ2) ∗ (E_rel_o e1' e2' ∗ G_rel γ1 γ2))
        from by sep_ac)) ?_
  refine entails_trans (sepConj_mono E_rel_o_elim E_rel_o_elim) ?_
  refine E_rel_intro (fun E1 E2 h1 h2 => ?_)
  refine entails_trans (sepConj_mono_l (entails_of_eq
    (show ((E_rel (M := M) (subst γ1 e1) (subst γ2 e2) ∗
        E_rel (M := M) (subst γ1 e1') (subst γ2 e2')) ∗ K_rel E1 E2) =
      (E_rel (M := M) (subst γ1 e1) (subst γ2 e2) ∗
        (K_rel E1 E2 ∗ E_rel (subst γ1 e1') (subst γ2 e2'))) from by sep_ac))) ?_
  exact entails_trans (sepConj_mono_l (sepConj_mono_r compat_ectx_update1)) E_rel_elimO

theorem compat_ectx_alloc {E1 E2 : Ectx} :
    K_rel (M := M) E1 E2 ⊢ K_rel (Ectx.allocE E1) (Ectx.allocE E2) := by
  refine K_rel_intro (fun v1 v2 h1 h2 => ?_)
  intro k hk
  obtain ⟨hval1, hval2⟩ := V_rel_isValue (sep_weaken_l k (sep_weaken_r k hk))
  show O_rel (h1, plug E1 (.alloc v1)) (h2, plug E2 (.alloc v2)) k
  refine O_rel_red_bupd (contextual_step_plug E1 (base_step.alloc hval1))
    (contextual_step_plug E2 (base_step.alloc hval2)) ?_
  refine entails_trans (entails_of_eq
    (show ((K_rel (M := M) E1 E2 ∗ V_rel (v1, v2)) ∗ heap_sat_gen (M := M) V_rel h1 h2) =
      (K_rel (M := M) E1 E2 ∗ (heap_sat_gen V_rel h1 h2 ∗ V_rel (v1, v2)))
        from by sep_ac)) ?_ k hk
  refine entails_trans (sepConj_mono_r (sepConj_mono_r HPred.later_intro)) ?_
  refine entails_trans (sepConj_mono_r
    (heap_sat_alloc (l1 := fresh h1) (l2 := fresh h2)
      (fresh_notMem h1) (fresh_notMem h2))) ?_
  refine entails_trans bupd_frame_l (bupd_mono ?_)
  refine entails_trans (sepConj_mono_r (sepConj_mono_r V_rel_loc_of_tied)) ?_
  refine entails_trans (entails_of_eq
    (show (K_rel (M := M) E1 E2 ∗
        (heap_sat_gen (M := M) V_rel (h1.insert (fresh h1) (some v1))
          (h2.insert (fresh h2) (some v2)) ∗
          V_rel (M := M) (.loc (fresh h1), .loc (fresh h2)))) =
      ((K_rel (M := M) E1 E2 ∗ V_rel (.loc (fresh h1), .loc (fresh h2))) ∗
        heap_sat_gen V_rel (h1.insert (fresh h1) (some v1))
          (h2.insert (fresh h2) (some v2))) from by sep_ac)) ?_
  exact entails_trans K_rel_elimO HPred.later_intro

theorem compat_alloc {n} {e1 e2 : Tm n} :
    E_rel_o (M := M) e1 e2 ⊢ E_rel_o (.alloc e1) (.alloc e2) := by
  refine E_rel_o_intro (fun γ1 γ2 => ?_)
  refine entails_trans E_rel_o_elim (E_rel_intro (fun E1 E2 h1 h2 => ?_))
  exact entails_trans (sepConj_mono_l (sepConj_mono_r compat_ectx_alloc)) E_rel_elimO

def LocFree {n} : Tm n → Prop
  | .var _ => True
  | .lam e => LocFree e
  | .app a b => LocFree a ∧ LocFree b
  | .loc _ => False
  | .alloc e => LocFree e
  | .deref e => LocFree e
  | .update a b => LocFree a ∧ LocFree b
  | .free e => LocFree e

theorem fundamental : ∀ {n} (e : Tm n), LocFree e → Trueₕ ⊢ E_rel_o (M := M) e e
  | _, .var x, _ => entails_trans (compat_var x) compat_val
  | _, .lam e, hlf => entails_trans (compat_lam (fundamental e hlf)) compat_val
  | _, .app a b, hlf =>
    entails_trans (valid_sep (fundamental a hlf.1) (fundamental b hlf.2)) compat_app
  | _, .loc _, hlf => absurd hlf (by simp [LocFree])
  | _, .alloc e, hlf => entails_trans (fundamental e hlf) compat_alloc
  | _, .deref e, hlf => entails_trans (fundamental e hlf) compat_deref
  | _, .update a b, hlf =>
    entails_trans (valid_sep (fundamental a hlf.1) (fundamental b hlf.2)) compat_update
  | _, .free e, hlf => entails_trans (fundamental e hlf) compat_free

theorem fundamental_at {n} (e : Tm n) (k : Knot M) (hlf : LocFree e) :
    E_rel_o (M := M) e e k :=
  fundamental e hlf k trivial

end LogRel

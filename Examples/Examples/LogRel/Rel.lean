import Indirection.ProgramLogic.Logic.Sep
import Examples.LogRel.World
import Examples.LogRel.Det

open scoped Classical
open scoped SepLogic
open Indirection
open Indirection.Generic hiding RawPredAt RawKnot Knot HPred
open Autosubst2

namespace LogRel

abbrev Cfg := Heap × CTm

theorem contextual_step_det_cfg {c1 c2 c3 : Cfg}
    (h2 : contextual_step c1 c2)
    (h3 : contextual_step c1 c3) :
    c2 = c3 := by
  obtain ⟨h, e1⟩ := c1
  obtain ⟨ha, ea⟩ := c2
  obtain ⟨hb, eb⟩ := c3
  obtain ⟨e1, e2⟩ := contextual_step_deterministic h2 h3
  simp_all

theorem contextual_step_terminates {c c' : Cfg}
    (hstep : contextual_step c c')
    (ht : terminates c') :
    terminates c := by
  obtain ⟨h, v, hv, hsteps⟩ := ht
  exact ⟨h, v, hv, Relation.ReflTransGen.head hstep hsteps⟩

section Observation

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

def Lfun (L : Cfg × Cfg → HPred M) (p : Cfg × Cfg) : HPred M :=
  prop (IsValue p.1.2 → terminates p.2) ∧ₕ
    (∀ₕ c1'. (prop (contextual_step p.1 c1') →ₕ |==> (▷ (L (c1', p.2)))))

theorem Lfun_contr : Contractive (Lfun (M := M)) := by
  intro P Q k hag p
  show Lfun P p k ↔ Lfun Q p k
  exact agreeAt_and agreeAt_refl (agreeAt_all fun c1' =>
    agreeAt_impl agreeAt_refl (agreeAt_bupd (agreeAt_later (hag (c1', p.2))))) k (le_refl _)

def L_rel : Cfg × Cfg → HPred M := fixpoint Lfun Lfun_contr

theorem L_rel_unfold : L_rel (M := M) = Lfun L_rel :=
  fixpoint_unfold Lfun Lfun_contr

def O_rel (c1 c2 : Cfg) : HPred M := L_rel (c1, c2) ∧ₕ L_rel (c2, c1)

theorem L_rel_intro {c1 c2 : Cfg} {k : Knot M}
    (hv : IsValue c1.2 → terminates c2)
    (hs : ∀ c1', contextual_step c1 c1' → (|==> (▷ L_rel (c1', c2))) k) :
    L_rel (c1, c2) k := by
  rw [show L_rel (M := M) (c1, c2) = Lfun L_rel (c1, c2) from congrFun L_rel_unfold (c1, c2)]
  refine ⟨hv, ?_⟩
  intro c1' k1 hfut hstep
  exact hpred_mono (|==> (▷ L_rel (c1', c2))) hfut (hs c1' hstep)

theorem L_rel_elim {c1 c2 : Cfg} {k : Knot M} (h : L_rel (c1, c2) k) :
    (IsValue c1.2 → terminates c2) ∧
      (∀ c1', contextual_step c1 c1' → (|==> (▷ L_rel (c1', c2))) k) := by
  rw [show L_rel (M := M) (c1, c2) = Lfun L_rel (c1, c2) from
    congrFun L_rel_unfold (c1, c2)] at h
  exact ⟨h.1, fun c1' hstep => h.2 c1' k (necR_ext_refl k) hstep⟩

theorem L_rel_refl_val {h : Heap} {w : CTm} (hw : IsValue w) :
    Trueₕ ⊢ L_rel (M := M) ((h, w), (h, w)) := by
  intro k _
  apply L_rel_intro
  · intro _; exact terminates_val hw
  · intro c1' hstep
    exact absurd hstep (not_contextual_step_val (h' := c1'.1) (e := c1'.2) hw)

theorem O_rel_refl_val {h : Heap} {w : CTm} (hw : IsValue w) :
    Trueₕ ⊢ O_rel (M := M) (h, w) (h, w) :=
  fun k ht => ⟨L_rel_refl_val hw k ht, L_rel_refl_val hw k ht⟩

theorem L_rel_red_l {c1 c1' c2 : Cfg} {k : Knot M}
    (hstep : contextual_step c1 c1')
    (he : (|==> (▷ L_rel (M := M) (c1', c2))) k) :
    L_rel (c1, c2) k := by
  apply L_rel_intro
  · intro hv
    exact absurd hstep (not_contextual_step_val (h' := c1'.1) (e := c1'.2) hv)
  · intro c1'' hstep'
    rw [contextual_step_det_cfg hstep' hstep]
    exact he

theorem L_rel_mono_r_elim {a b c : Cfg} {k : Knot M}
    (h : (□ (∀ₕ c. (L_rel (M := M) (c, a) -∗ L_rel (c, b)))) k)
    (hc : L_rel (c, a) k) :
    L_rel (c, b) k :=
  wand_elim_r k
    (sepConj_mono_r (entails_trans persistently_elim (HPred.all_elim c)) k
      (Persistent.and_sep
        ⟨fun _ hk =>
          persistently_idem (P := ∀ₕ c. (L_rel (M := M) (c, a) -∗ L_rel (c, b))) ▸ hk,
          persistently_elim⟩
        k ⟨hc, h⟩))

theorem L_rel_mono_r {a b : Cfg} (ht : terminates a → terminates b) :
    Trueₕ ⊢ □ (∀ₕ c. (L_rel (M := M) (c, a) -∗ L_rel (c, b))) := by
  have hpers : ▷ (□ (∀ₕ c. (L_rel (M := M) (c, a) -∗ L_rel (c, b)))) ⊢
      □ (▷ (□ (∀ₕ c. (L_rel (M := M) (c, a) -∗ L_rel (c, b))))) := by
    conv_lhs => rw [persistently_idem]
    exact persistently_later
  have hbody : ∀ c : Cfg,
      (▷ (□ (∀ₕ c. (L_rel (M := M) (c, a) -∗ L_rel (c, b)))) ∗ L_rel (M := M) (c, a)) ⊢
        L_rel (c, b) := by
    intro c k hk
    obtain ⟨h1, h2⟩ := L_rel_elim (sep_weaken_l k hk)
    apply L_rel_intro
    · exact fun hv => ht (h1 hv)
    · intro c1 hs
      have hsep : ((|==> (▷ L_rel (M := M) (c1, a))) ∗
          ▷ (□ (∀ₕ c. (L_rel (M := M) (c, a) -∗ L_rel (c, b))))) k :=
        Persistent.and_sep ⟨hpers, persistently_elim⟩ k ⟨h2 c1 hs, sep_weaken_r k hk⟩
      refine bupd_mono (entails_trans later_sepConj_mpr (HPred.later_mono ?_)) k
        (bupd_frame_r k hsep)
      exact fun w hw => L_rel_mono_r_elim (sep_weaken_l w hw) (sep_weaken_r w hw)
  exact HPred.loeb (fun k hk =>
    persistently_mono (HPred.all_intro (fun c => wand_intro_r (hbody c))) k (hpers k hk))

theorem L_rel_red_r {c2 c2' : Cfg} (hstep : contextual_step c2 c2') :
    ∀ (k : Knot M) (c1 : Cfg), L_rel (c1, c2') k → L_rel (c1, c2) k :=
  fun k _ h => L_rel_mono_r_elim (L_rel_mono_r (contextual_step_terminates hstep) k trivial) h

theorem O_rel_red_l {c1 c1' c2 : Cfg} {k : Knot M}
    (hstep : contextual_step c1 c1')
    (he : O_rel (M := M) c1' c2 k) :
    O_rel c1 c2 k :=
  ⟨L_rel_red_l hstep (bupd_intro k (HPred.later_intro k he.1)),
    L_rel_red_r hstep k c2 he.2⟩

theorem O_rel_red_both {c1 c1' c2 c2' : Cfg} {k : Knot M}
    (h1 : contextual_step c1 c1')
    (h2 : contextual_step c2 c2')
    (he : (▷ O_rel (M := M) c1' c2') k) :
    O_rel c1 c2 k := by
  rw [O_rel, HPred.later_and] at he
  obtain ⟨he1, he2⟩ := he
  refine ⟨?_, ?_⟩
  · exact L_rel_red_l h1 (bupd_intro k (fun w hlt => L_rel_red_r h2 w c1' (he1 w hlt)))
  · exact L_rel_red_l h2 (bupd_intro k (fun w hlt => L_rel_red_r h1 w c2' (he2 w hlt)))

theorem L_rel_stuck_l {c1 c2 : Cfg}
    (hnv : ¬ IsValue c1.2)
    (hns : ∀ c1', ¬ contextual_step c1 c1') :
    Trueₕ ⊢ L_rel (M := M) (c1, c2) := by
  intro k _
  apply L_rel_intro
  · intro hv; exact absurd hv hnv
  · intro c1' hstep; exact absurd hstep (hns c1')

theorem O_rel_stuck {c1 c2 : Cfg}
    (hnv1 : ¬ IsValue c1.2)
    (hns1 : ∀ c', ¬ contextual_step c1 c')
    (hnv2 : ¬ IsValue c2.2)
    (hns2 : ∀ c', ¬ contextual_step c2 c') :
    Trueₕ ⊢ O_rel (M := M) c1 c2 :=
  fun k ht => ⟨L_rel_stuck_l hnv1 hns1 k ht, L_rel_stuck_l hnv2 hns2 k ht⟩

end Observation

section Agreement

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

theorem cellsOf_agree {V W : CTm × CTm → HPred M} {T : RAMap Loc (Ag Loc)} {h1 h2 : Heap}
    {n : ℕ} (h : ∀ p, AgreeLt n (V p) (W p)) :
    AgreeAt n (cellsOf V T h1 h2) (cellsOf W T h1 h2) :=
  agreeAt_all (fun _ => agreeAt_all (fun _ => agreeAt_all (fun v1 => agreeAt_all (fun v2 =>
    agreeAt_impl agreeAt_refl (agreeAt_later (h (v1, v2)))))))

end Agreement

section Carriers

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M] [InG M TieF]

def Kpre (V : CTm × CTm → HPred M) (E1 E2 : Ectx) : HPred M :=
  ∀ₕ v1 v2. (V (v1, v2) -∗
    (∀ₕ h1 h2. (heap_sat_gen V h1 h2 -∗
      O_rel (h1, plug E1 v1) (h2, plug E2 v2))))

def Rpre (V : CTm × CTm → HPred M) (e1 e2 : CTm) : HPred M :=
  ∀ₕ E1 E2. ((▷ (Kpre V E1 E2)) -∗
    (∀ₕ h1 h2. (heap_sat_gen V h1 h2 -∗
      O_rel (h1, plug E1 e1) (h2, plug E2 e2))))

def Vbody (V : CTm × CTm → HPred M) (p : CTm × CTm) : HPred M :=
  match p.1, p.2 with
  | .lam e1, .lam e2 =>
    □ (∀ₕ u1 u2. (prop (IsValue u1 ∧ IsValue u2) →ₕ
      ((▷ (V (u1, u2))) -∗ Rpre V (.app (.lam e1) u1) (.app (.lam e2) u2))))
  | .loc l1, .loc l2 => tied l1 l2
  | _, _ => Falseₕ

def Vfun (V : CTm × CTm → HPred M) (p : CTm × CTm) : HPred M :=
  prop (IsValue p.1 ∧ IsValue p.2) ∧ₕ Vbody V p

theorem heap_sat_gen_agree {V W : CTm × CTm → HPred M} {h1 h2 : Heap} {n : ℕ}
    (h : ∀ p, AgreeLt n (V p) (W p)) :
    AgreeAt n (heap_sat_gen V h1 h2) (heap_sat_gen W h1 h2) :=
  agreeAt_ex fun _ => agreeAt_and agreeAt_refl (agreeAt_sep agreeAt_refl (cellsOf_agree h))

theorem Kpre_agree {V W : CTm × CTm → HPred M} {E1 E2 : Ectx} {n : ℕ}
    (h : ∀ p, AgreeAt n (V p) (W p)) :
    AgreeAt n (Kpre V E1 E2) (Kpre W E1 E2) :=
  agreeAt_all (fun v1 => agreeAt_all (fun v2 =>
    agreeAt_wand (h (v1, v2)) (agreeAt_all (fun _ => agreeAt_all (fun _ =>
      agreeAt_wand (heap_sat_gen_agree (fun p k hk => h p k (Nat.le_of_lt hk))) agreeAt_refl)))))

theorem Rpre_agree {V W : CTm × CTm → HPred M} {e1 e2 : CTm} {n : ℕ}
    (h : ∀ p, AgreeLt n (V p) (W p)) :
    AgreeAt n (Rpre V e1 e2) (Rpre W e1 e2) :=
  agreeAt_all (fun _ => agreeAt_all (fun _ =>
    agreeAt_wand
      (agreeAt_later (fun k hk =>
        Kpre_agree (fun p => agreeAt_of_agreeLt (h p) hk) k (le_refl _)))
      (agreeAt_all (fun _ => agreeAt_all (fun _ =>
        agreeAt_wand (heap_sat_gen_agree h) agreeAt_refl)))))

theorem Vbody_agree {V W : CTm × CTm → HPred M} {p : CTm × CTm} {n : ℕ}
    (h : ∀ p, AgreeLt n (V p) (W p)) :
    AgreeAt n (Vbody V p) (Vbody W p) := by
  intro k hk
  show Vbody V p k ↔ Vbody W p k
  unfold Vbody
  split
  · exact agreeAt_pers (agreeAt_all (fun u1 => agreeAt_all (fun u2 =>
      agreeAt_impl agreeAt_refl
        (agreeAt_wand (agreeAt_later (h (u1, u2))) (Rpre_agree h))))) k hk
  all_goals rfl

theorem Vfun_contr : Contractive (Vfun (M := M)) := by
  intro V W k hag p
  show Vfun V p k ↔ Vfun W p k
  exact and_congr Iff.rfl (Vbody_agree (n := k.level) hag k (le_refl _))

def V_rel : CTm × CTm → HPred M := fixpoint Vfun Vfun_contr

theorem V_rel_unfold : V_rel (M := M) = Vfun V_rel :=
  fixpoint_unfold Vfun Vfun_contr

def R_rel (e1 e2 : CTm) : HPred M := Rpre V_rel e1 e2

def K_rel (E1 E2 : Ectx) : HPred M := Kpre V_rel E1 E2

def E_rel (e1 e2 : CTm) : HPred M :=
  ∀ₕ E1 E2. (K_rel E1 E2 -∗
    (∀ₕ h1 h2. (heap_sat_gen V_rel h1 h2 -∗
      O_rel (h1, plug E1 e1) (h2, plug E2 e2))))

theorem V_rel_isValue {v1 v2 : CTm} {k : Knot M} (hv : V_rel (v1, v2) k) :
    IsValue v1 ∧ IsValue v2 := by
  rw [show V_rel (M := M) (v1, v2) = Vfun V_rel (v1, v2) from
    congrFun V_rel_unfold (v1, v2)] at hv
  exact ⟨hv.1.1, hv.1.2⟩

theorem V_rel_loc_iff {l1 l2 : Loc} {k : Knot M} :
    V_rel (M := M) (.loc l1, .loc l2) k ↔ tied l1 l2 k := by
  rw [show V_rel (M := M) (Tm.loc l1, Tm.loc l2) = Vfun V_rel (Tm.loc l1, Tm.loc l2) from
    congrFun V_rel_unfold (Tm.loc l1, Tm.loc l2)]
  unfold Vfun Vbody
  exact ⟨fun h => h.2, fun ht => ⟨⟨by simp, by simp⟩, ht⟩⟩

theorem V_rel_loc_of_tied {l1 l2 : Loc} :
    tied (M := M) l1 l2 ⊢ V_rel (.loc l1, .loc l2) :=
  fun _ ht => V_rel_loc_iff.mpr ht

theorem V_rel_intro_lam {e1 e2 : Tm 1} {k : Knot M}
    (hbody : (□ (∀ₕ u1 u2. (prop (IsValue u1 ∧ IsValue u2) →ₕ
      ((▷ (V_rel (M := M) (u1, u2))) -∗
        Rpre V_rel (.app (.lam e1) u1) (.app (.lam e2) u2))))) k) :
    V_rel (.lam e1, .lam e2) k := by
  rw [show V_rel (M := M) (Tm.lam e1, Tm.lam e2) = Vfun V_rel (Tm.lam e1, Tm.lam e2) from
    congrFun V_rel_unfold (Tm.lam e1, Tm.lam e2)]
  exact ⟨⟨by simp, by simp⟩, hbody⟩

theorem V_rel_elim_lam {e1 e2 : Tm 1} {k : Knot M}
    (hv : V_rel (M := M) (.lam e1, .lam e2) k) :
    (□ (∀ₕ u1 u2. (prop (IsValue u1 ∧ IsValue u2) →ₕ
      ((▷ (V_rel (M := M) (u1, u2))) -∗
        Rpre V_rel (.app (.lam e1) u1) (.app (.lam e2) u2))))) k := by
  rw [show V_rel (M := M) (Tm.lam e1, Tm.lam e2) = Vfun V_rel (Tm.lam e1, Tm.lam e2) from
    congrFun V_rel_unfold (Tm.lam e1, Tm.lam e2)] at hv
  exact hv.2

theorem V_rel_shape {v1 v2 : CTm} {k : Knot M} (hv : V_rel (M := M) (v1, v2) k) :
    (∃ e1 e2, v1 = .lam e1 ∧ v2 = .lam e2) ∨
      (∃ l1 l2, v1 = .loc l1 ∧ v2 = .loc l2) := by
  rw [show V_rel (M := M) (v1, v2) = Vfun V_rel (v1, v2) from
    congrFun V_rel_unfold (v1, v2)] at hv
  obtain ⟨_, hbody⟩ := hv
  unfold Vbody at hbody
  match hp1 : v1, hp2 : v2 with
  | .lam e1, .lam e2 => exact Or.inl ⟨e1, e2, rfl, rfl⟩
  | .loc l1, .loc l2 => exact Or.inr ⟨l1, l2, rfl, rfl⟩
  | .lam _, .var _ => simp at hbody; exact hbody.elim
  | .lam _, .app _ _ => simp at hbody; exact hbody.elim
  | .lam _, .loc _ => simp at hbody; exact hbody.elim
  | .lam _, .alloc _ => simp at hbody; exact hbody.elim
  | .lam _, .deref _ => simp at hbody; exact hbody.elim
  | .lam _, .update _ _ => simp at hbody; exact hbody.elim
  | .lam _, .free _ => simp at hbody; exact hbody.elim
  | .loc _, .var _ => simp at hbody; exact hbody.elim
  | .loc _, .lam _ => simp at hbody; exact hbody.elim
  | .loc _, .app _ _ => simp at hbody; exact hbody.elim
  | .loc _, .alloc _ => simp at hbody; exact hbody.elim
  | .loc _, .deref _ => simp at hbody; exact hbody.elim
  | .loc _, .update _ _ => simp at hbody; exact hbody.elim
  | .loc _, .free _ => simp at hbody; exact hbody.elim
  | .var _, _ => simp at hbody; exact hbody.elim
  | .app _ _, _ => simp at hbody; exact hbody.elim
  | .alloc _, _ => simp at hbody; exact hbody.elim
  | .deref _, _ => simp at hbody; exact hbody.elim
  | .update _ _, _ => simp at hbody; exact hbody.elim
  | .free _, _ => simp at hbody; exact hbody.elim

theorem persistent_V_rel {v1 v2 : CTm} : Persistent (V_rel (M := M) (v1, v2)) := by
  refine ⟨?_, persistently_elim⟩
  intro k hv
  rcases V_rel_shape hv with ⟨e1, e2, he1, he2⟩ | ⟨l1, l2, hl1, hl2⟩
  · subst he1 he2
    show V_rel (Tm.lam e1, Tm.lam e2) (coreW k)
    exact V_rel_intro_lam ((entails_of_eq persistently_idem) k (V_rel_elim_lam hv))
  · subst hl1 hl2
    show V_rel (Tm.loc l1, Tm.loc l2) (coreW k)
    exact V_rel_loc_iff.mpr (persistent_tied.intro k (V_rel_loc_iff.mp hv))

theorem V_rel_dup {v1 v2 : CTm} :
    V_rel (M := M) (v1, v2) ⊢ (V_rel (v1, v2) ∗ V_rel (v1, v2)) :=
  Persistent.dup persistent_V_rel

theorem K_rel_intro {X : HPred M} {E1 E2 : Ectx}
    (h : ∀ v1 v2 h1 h2,
      ((X ∗ V_rel (v1, v2)) ∗ heap_sat_gen V_rel h1 h2) ⊢
        O_rel (h1, plug E1 v1) (h2, plug E2 v2)) :
    X ⊢ K_rel E1 E2 :=
  HPred.all_intro (fun v1 => HPred.all_intro (fun v2 => wand_intro_r
    (HPred.all_intro (fun h1 => HPred.all_intro (fun h2 =>
      wand_intro_r (h v1 v2 h1 h2))))))

theorem E_rel_intro {X : HPred M} {e1 e2 : CTm}
    (h : ∀ E1 E2 h1 h2,
      ((X ∗ K_rel E1 E2) ∗ heap_sat_gen V_rel h1 h2) ⊢
        O_rel (h1, plug E1 e1) (h2, plug E2 e2)) :
    X ⊢ E_rel e1 e2 :=
  HPred.all_intro (fun E1 => HPred.all_intro (fun E2 => wand_intro_r
    (HPred.all_intro (fun h1 => HPred.all_intro (fun h2 =>
      wand_intro_r (h E1 E2 h1 h2))))))

theorem R_rel_intro {X : HPred M} {e1 e2 : CTm}
    (h : ∀ E1 E2 h1 h2,
      ((X ∗ (▷ K_rel E1 E2)) ∗ heap_sat_gen V_rel h1 h2) ⊢
        O_rel (h1, plug E1 e1) (h2, plug E2 e2)) :
    X ⊢ R_rel e1 e2 :=
  HPred.all_intro (fun E1 => HPred.all_intro (fun E2 => wand_intro_r
    (HPred.all_intro (fun h1 => HPred.all_intro (fun h2 =>
      wand_intro_r (h E1 E2 h1 h2))))))

theorem K_rel_elimO {E1 E2 : Ectx} {v1 v2 : CTm} {h1 h2 : Heap} :
    ((K_rel (M := M) E1 E2 ∗ V_rel (v1, v2)) ∗ heap_sat_gen V_rel h1 h2) ⊢
      O_rel (h1, plug E1 v1) (h2, plug E2 v2) :=
  entails_trans
    (sepConj_mono_l (entails_trans (sepConj_mono_l
      (entails_trans (HPred.all_elim v1) (HPred.all_elim v2))) wand_elim_l))
    (entails_trans (sepConj_mono_l
      (entails_trans (HPred.all_elim h1) (HPred.all_elim h2))) wand_elim_l)

theorem E_rel_elimO {e1 e2 : CTm} {E1 E2 : Ectx} {h1 h2 : Heap} :
    ((E_rel (M := M) e1 e2 ∗ K_rel E1 E2) ∗ heap_sat_gen V_rel h1 h2) ⊢
      O_rel (h1, plug E1 e1) (h2, plug E2 e2) :=
  entails_trans
    (sepConj_mono_l (entails_trans (sepConj_mono_l
      (entails_trans (HPred.all_elim E1) (HPred.all_elim E2))) wand_elim_l))
    (entails_trans (sepConj_mono_l
      (entails_trans (HPred.all_elim h1) (HPred.all_elim h2))) wand_elim_l)

theorem R_rel_elimO {e1 e2 : CTm} {E1 E2 : Ectx} {h1 h2 : Heap} :
    ((R_rel (M := M) e1 e2 ∗ (▷ K_rel E1 E2)) ∗ heap_sat_gen V_rel h1 h2) ⊢
      O_rel (h1, plug E1 e1) (h2, plug E2 e2) :=
  entails_trans
    (sepConj_mono_l (entails_trans (sepConj_mono_l
      (entails_trans (HPred.all_elim E1) (HPred.all_elim E2))) wand_elim_l))
    (entails_trans (sepConj_mono_l
      (entails_trans (HPred.all_elim h1) (HPred.all_elim h2))) wand_elim_l)

omit [InG M TieF] in
theorem O_rel_red_bupd {c1 c1' c2 c2' : Cfg} {k : Knot M}
    (h1 : contextual_step c1 c1')
    (h2 : contextual_step c2 c2')
    (he : (|==> (▷ O_rel (M := M) c1' c2')) k) :
    O_rel c1 c2 k := by
  refine ⟨L_rel_red_l h1 ?_, L_rel_red_l h2 ?_⟩
  · exact bupd_mono (HPred.later_mono (fun w (hw : O_rel (M := M) c1' c2' w) => L_rel_red_r h2 w c1' hw.1)) k he
  · exact bupd_mono (HPred.later_mono (fun w (hw : O_rel (M := M) c1' c2' w) => L_rel_red_r h1 w c2' hw.2)) k he

theorem app_loc_plug_stuck {E : Ectx} {l : Loc} {u : CTm} (hu : IsValue u) {h : Heap} :
    (¬ IsValue (plug E (Tm.app (.loc l) u))) ∧
      (∀ c', ¬ contextual_step (h, plug E (Tm.app (.loc l) u)) c') := by
  have hpr : potential_redex (Tm.app (.loc l) u) := .app _ _ (IsValue_loc l) hu
  refine ⟨?_, ?_⟩
  · intro hval
    have hE := plug_val hval; subst hE
    simp only [plug] at hval
    exact (IsValue_app _ _) hval
  · rintro ⟨h', e'⟩ ⟨E0, r, r', hbase, heq1, heq2⟩
    have hpr' : potential_redex r := base_step_potential_redex hbase
    obtain ⟨_, hr⟩ := unique_decomposition hpr hpr' heq1
    subst hr
    cases hbase

theorem compat_val_closed {v1 v2 : CTm} :
    V_rel (M := M) (v1, v2) ⊢ E_rel v1 v2 := by
  refine E_rel_intro (fun E1 E2 h1 h2 => ?_)
  refine entails_trans (sepConj_mono_l (entails_of_eq (by sep_ac))) K_rel_elimO

theorem compat_app_closed_val {v1 v2 u1 u2 : CTm} :
    (V_rel (M := M) (v1, v2) ∗ V_rel (u1, u2)) ⊢ E_rel (.app v1 u1) (.app v2 u2) := by
  refine E_rel_intro (fun E1 E2 h1 h2 => ?_)
  intro k hk
  have hvv := sep_weaken_r k (sep_weaken_r k hk)
  have hv : V_rel (M := M) (v1, v2) k := sep_weaken_r k hvv
  have hu : V_rel (M := M) (u1, u2) k := sep_weaken_l k hvv
  obtain ⟨hval1, hval2⟩ := V_rel_isValue hu
  rcases V_rel_shape hv with ⟨e1, e2, he1, he2⟩ | ⟨l1, l2, hl1, hl2⟩
  · subst he1 he2
    have hstep : V_rel (M := M) (Tm.lam e1, Tm.lam e2) ⊢
        ((▷ V_rel (M := M) (u1, u2)) -∗
          Rpre V_rel (.app (.lam e1) u1) (.app (.lam e2) u2)) :=
      fun k1 hk1 =>
        (persistently_elim k1 (V_rel_elim_lam hk1)) u1 u2 k1 (necR_ext_refl k1)
          ⟨hval1, hval2⟩
    refine entails_trans (sepConj_mono_l (sepConj_mono_l
      (sepConj_mono hstep HPred.later_intro))) ?_ k hk
    refine entails_trans (sepConj_mono_l (sepConj_mono_l wand_elim_l)) ?_
    exact entails_trans (sepConj_mono_l (sepConj_mono_r HPred.later_intro)) R_rel_elimO
  · subst hl1 hl2
    obtain ⟨hnv1, hns1⟩ := app_loc_plug_stuck (E := E1) (l := l1) hval1 (h := h1)
    obtain ⟨hnv2, hns2⟩ := app_loc_plug_stuck (E := E2) (l := l2) hval2 (h := h2)
    exact O_rel_stuck hnv1 hns1 hnv2 hns2 k trivial

theorem contextual_step_anyheap_comp {e e' : CTm} (E : Ectx) (h : Heap)
    (hstep : ∀ h0 : Heap, contextual_step (h0, e) (h0, e')) :
    contextual_step (h, plug E e) (h, plug E e') := by
  obtain ⟨E0, a, b, hb, ha, hb'⟩ := hstep h
  simp only at ha hb'
  exact ⟨ectx_comp E E0, a, b, hb, by rw [ha, plug_comp], by rw [hb', plug_comp]⟩

theorem R_rel_red_both {e1 e1' e2 e2' : CTm}
    (h1 : ∀ h0 : Heap, contextual_step (h0, e1) (h0, e1'))
    (h2 : ∀ h0 : Heap, contextual_step (h0, e2) (h0, e2')) :
    (▷ E_rel (M := M) e1' e2') ⊢ R_rel e1 e2 := by
  refine R_rel_intro (fun E1 E2 hh1 hh2 => ?_)
  intro k hk
  refine O_rel_red_both (contextual_step_anyheap_comp E1 hh1 h1)
    (contextual_step_anyheap_comp E2 hh2 h2) ?_
  refine entails_trans (sepConj_mono_r HPred.later_intro) ?_ k hk
  refine entails_trans (sepConj_mono_l later_sepConj_mpr) ?_
  exact entails_trans later_sepConj_mpr (HPred.later_mono E_rel_elimO)

theorem K_rel_hole_refl : Trueₕ ⊢ K_rel (M := M) Ectx.hole Ectx.hole := by
  refine K_rel_intro (fun v1 v2 h1 h2 => ?_)
  intro k hk
  obtain ⟨hval1, hval2⟩ := V_rel_isValue (sep_weaken_l k (sep_weaken_r k hk))
  simp only [plug]
  refine ⟨?_, ?_⟩
  · apply L_rel_intro
    · intro _; exact terminates_val hval2
    · intro c1' hstep
      exact absurd hstep (not_contextual_step_val (h' := c1'.1) (e := c1'.2) hval1)
  · apply L_rel_intro
    · intro _; exact terminates_val hval1
    · intro c1' hstep
      exact absurd hstep (not_contextual_step_val (h' := c1'.1) (e := c1'.2) hval2)

end Carriers

end LogRel

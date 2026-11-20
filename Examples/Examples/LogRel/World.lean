import Indirection.ProgramLogic.Logic.GhostMap
import Examples.LogRel.Op

open scoped Classical
open scoped SepLogic
open Indirection
open Autosubst2

namespace LogRel

abbrev TieF : Type → Type := MapF (Ag Loc)

def γtie : Loc := 0

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M] [InG M TieF]

abbrev tieAuth (T : RAMap Loc (Ag Loc)) : HPred M := mapAuth γtie T

abbrev tied (l1 l2 : Loc) : HPred M := mapFrag γtie l1 (Ag.mk l2)

def tiedIn (T : RAMap Loc (Ag Loc)) (l1 l2 : Loc) : Prop := T.lookup l1 = some (Ag.mk l2)

theorem persistent_tied {l1 l2 : Loc} :
    Persistent (tied (M := M) l1 l2) :=
  persistent_mapFrag_ag

theorem tied_dup {l1 l2 : Loc} :
    tied (M := M) l1 l2 ⊢ (tied l1 l2 ∗ tied l1 l2) :=
  mapFrag_ag_dup

theorem tied_agree {T : RAMap Loc (Ag Loc)} {l1 l2 : Loc} {X : HPred M} {k : Knot M}
    (h : ((tieAuth (M := M) T ∗ tied l1 l2) ∗ X) k) :
    tiedIn T l1 l2 :=
  mapAuth_agree_ag _ (sep_weaken_r k h)

theorem tied_func {l1 l2 l2' : Loc} {X : HPred M} {k : Knot M}
    (h : ((tied (M := M) l1 l2 ∗ tied l1 l2') ∗ X) k) :
    l2 = l2' :=
  mapFrag_ag_agree _ (sep_weaken_r k h)

theorem tieAuth_valid {T : RAMap Loc (Ag Loc)} {k : Knot M} (h : tieAuth (M := M) T k) :
    RA.valid T :=
  mapAuth_valid _ h

theorem tieAuth_alloc {T : RAMap Loc (Ag Loc)} {l1 l2 : Loc} (hl : T.lookup l1 = none) :
    tieAuth (M := M) T ⊢ |==> (tieAuth (T.insert l1 (Ag.mk l2)) ∗ tied l1 l2) :=
  mapAuth_alloc_at hl (Ag.valid_mk l2)

def tieWF (T : RAMap Loc (Ag Loc)) (h1 h2 : Heap) : Prop :=
  (∀ l1 l1' l2, tiedIn T l1 l2 → tiedIn T l1' l2 → l1 = l1') ∧
  (∀ l1 l2, tiedIn T l1 l2 → l1 ∈ h1 ∧ l2 ∈ h2) ∧
  (∀ l1 l2, tiedIn T l1 l2 → (live h1 l1 ↔ live h2 l2))

theorem Ag_mk_inj {a b : Loc} (h : (Ag.mk a : Ag Loc) = Ag.mk b) : a = b := by
  have hs : ({a} : Set Loc) = {b} := congrArg Subtype.val h
  simpa using hs

theorem tiedIn_func {T : RAMap Loc (Ag Loc)} {l1 l2 l2' : Loc}
    (h1 : tiedIn T l1 l2)
    (h2 : tiedIn T l1 l2') :
    l2 = l2' := by
  rw [tiedIn, h1] at h2
  injection h2 with h2
  exact Ag_mk_inj h2

def cellsOf (R : CTm × CTm → HPred M) (T : RAMap Loc (Ag Loc)) (h1 h2 : Heap) : HPred M :=
  ∀ₕ l1 l2 v1 v2.
    (prop (tiedIn T l1 l2 ∧ liveVal h1 l1 v1 ∧ liveVal h2 l2 v2) →ₕ ▷ (R (v1, v2)))

omit [InG M TieF] in
theorem cellsOf_elim {R : CTm × CTm → HPred M} {T : RAMap Loc (Ag Loc)} {h1 h2 : Heap}
    {l1 l2 : Loc} {v1 v2 : CTm} {k : Knot M}
    (h : cellsOf R T h1 h2 k)
    (ht : tiedIn T l1 l2)
    (hv1 : liveVal h1 l1 v1)
    (hv2 : liveVal h2 l2 v2) :
    (▷ (R (v1, v2))) k :=
  h l1 l2 v1 v2 k (necR_ext_refl k) ⟨ht, hv1, hv2⟩

omit [InG M TieF] in
theorem cellsOf_intro {R : CTm × CTm → HPred M} {T : RAMap Loc (Ag Loc)} {h1 h2 : Heap}
    {k : Knot M}
    (h : ∀ l1 l2 v1 v2, tiedIn T l1 l2 → liveVal h1 l1 v1 → liveVal h2 l2 v2 →
      (▷ (R (v1, v2))) k) :
    cellsOf R T h1 h2 k :=
  fun l1 l2 v1 v2 _ hfut hg =>
    hpred_mono (▷ (R (v1, v2))) hfut (h l1 l2 v1 v2 hg.1 hg.2.1 hg.2.2)

def heap_sat_gen (R : CTm × CTm → HPred M) (h1 h2 : Heap) : HPred M :=
  ∃ₛ T, prop (tieWF T h1 h2) ∧ₕ (tieAuth T ∗ cellsOf R T h1 h2)

omit [InG M TieF] in
theorem sepConj_and {P Q : HPred M} : (P ∗ Q) ⊢ P ∧ₕ Q :=
  HPred.and_intro sep_weaken_r sep_weaken_l

theorem tieWF_notTied_left {T : RAMap Loc (Ag Loc)} {h1 h2 : Heap} {l1 l2 : Loc}
    (hwf : tieWF T h1 h2)
    (hfresh : l1 ∉ h1) :
    ¬ tiedIn T l1 l2 :=
  fun ht => hfresh (hwf.2.1 l1 l2 ht).1

theorem tieWF_notTied_right {T : RAMap Loc (Ag Loc)} {h1 h2 : Heap} {l1 l2 : Loc}
    (hwf : tieWF T h1 h2)
    (hfresh : l2 ∉ h2) :
    ¬ tiedIn T l1 l2 :=
  fun ht => hfresh (hwf.2.1 l1 l2 ht).2

theorem heap_sat_freshK {T : RAMap Loc (Ag Loc)} {h1 h2 : Heap} {l1 : Loc}
    (hv : RA.valid T)
    (hwf : tieWF T h1 h2)
    (hfresh : l1 ∉ h1) :
    T.lookup l1 = none := by
  cases hl : T.lookup l1 with
  | none => rfl
  | some a =>
    have hva : RA.valid a := by
      have := hv l1
      rw [hl] at this
      exact this
    obtain ⟨x, hx⟩ := hva
    exact absurd (show tiedIn T l1 x from by
      rw [tiedIn, hl]
      exact congrArg some (Subtype.ext hx)) (tieWF_notTied_left hwf hfresh)

omit [InG M TieF] in
theorem cellsOf_free {R : CTm × CTm → HPred M} {T : RAMap Loc (Ag Loc)} {h1 h2 : Heap}
    {l1 l2 : Loc}
    (hwf : tieWF T h1 h2)
    (ht : tiedIn T l1 l2) :
    cellsOf R T h1 h2 ⊢
      cellsOf R T (h1.insert l1 none) (h2.insert l2 none) := by
  intro k hk
  refine cellsOf_intro (fun la lb w1 w2 hta hr1 hr2 => ?_)
  by_cases hla : la = l1
  · subst hla
    rw [liveVal, Finmap.lookup_insert] at hr1
    exact absurd hr1 (by simp)
  · have hlb : lb ≠ l2 := fun he => hla (hwf.1 la l1 l2 (he ▸ hta) ht)
    rw [liveVal, Finmap.lookup_insert_of_ne _ hla] at hr1
    rw [liveVal, Finmap.lookup_insert_of_ne _ hlb] at hr2
    exact cellsOf_elim hk hta hr1 hr2

theorem tieWF_free {T : RAMap Loc (Ag Loc)} {h1 h2 : Heap} {l1 l2 : Loc}
    (hwf : tieWF T h1 h2)
    (ht : tiedIn T l1 l2) :
    tieWF T (h1.insert l1 none) (h2.insert l2 none) := by
  refine ⟨hwf.1, ?_, ?_⟩
  · intro la lb hta
    obtain ⟨hm1, hm2⟩ := hwf.2.1 la lb hta
    exact ⟨Finmap.mem_insert.mpr (Or.inr hm1), Finmap.mem_insert.mpr (Or.inr hm2)⟩
  · intro la lb hta
    by_cases hla : la = l1
    · subst hla
      have hlb : lb = l2 := tiedIn_func hta ht
      subst hlb
      constructor <;> rintro ⟨w, hw⟩ <;>
        · rw [Finmap.lookup_insert] at hw; simp at hw
    · have hlb : lb ≠ l2 := fun he => hla (hwf.1 la l1 l2 (he ▸ hta) ht)
      have e1 : (h1.insert l1 none).lookup la = h1.lookup la :=
        Finmap.lookup_insert_of_ne _ hla
      have e2 : (h2.insert l2 none).lookup lb = h2.lookup lb :=
        Finmap.lookup_insert_of_ne _ hlb
      simp only [live, e1, e2]
      exact hwf.2.2 la lb hta

theorem heap_sat_free {R : CTm × CTm → HPred M} {h1 h2 : Heap} {l1 l2 : Loc} :
    (heap_sat_gen (M := M) R h1 h2 ∗ tied l1 l2) ⊢
      heap_sat_gen R (h1.insert l1 none) (h2.insert l2 none) := by
  refine ex_sep_elim (fun T => ?_)
  refine and_pure_sep_l (fun hwf => ?_)
  intro k hk
  have hperm : ((tieAuth (M := M) T ∗ cellsOf R T h1 h2) ∗ tied l1 l2) =
      ((tieAuth (M := M) T ∗ tied l1 l2) ∗ cellsOf R T h1 h2) := by sep_ac
  have ht : tiedIn T l1 l2 := tied_agree (entails_of_eq hperm k hk)
  refine ⟨T, tieWF_free hwf ht, ?_⟩
  exact sepConj_mono entails_refl (cellsOf_free hwf ht) k (sep_weaken_r k hk)

omit [InG M TieF] in
theorem cellsOf_update {R : CTm × CTm → HPred M} {T : RAMap Loc (Ag Loc)} {h1 h2 : Heap}
    {l1 l2 : Loc} {v1 v2 : CTm} {k : Knot M}
    (hwf : tieWF T h1 h2)
    (ht : tiedIn T l1 l2)
    (hk : cellsOf R T h1 h2 k)
    (hlater : (▷ (R (v1, v2))) k) :
    cellsOf R T (h1.insert l1 (some v1)) (h2.insert l2 (some v2)) k := by
  refine cellsOf_intro (fun la lb w1 w2 hta hr1 hr2 => ?_)
  by_cases hla : la = l1
  · subst hla
    have hlb : lb = l2 := tiedIn_func hta ht
    subst hlb
    rw [liveVal, Finmap.lookup_insert] at hr1
    rw [liveVal, Finmap.lookup_insert] at hr2
    injection hr1 with e1; injection e1 with e1
    injection hr2 with e2; injection e2 with e2
    subst e1; subst e2
    exact hlater
  · have hlb : lb ≠ l2 := fun he => hla (hwf.1 la l1 l2 (he ▸ hta) ht)
    rw [liveVal, Finmap.lookup_insert_of_ne _ hla] at hr1
    rw [liveVal, Finmap.lookup_insert_of_ne _ hlb] at hr2
    exact cellsOf_elim hk hta hr1 hr2

theorem tieWF_update {T : RAMap Loc (Ag Loc)} {h1 h2 : Heap} {l1 l2 : Loc} {v1 v2 : CTm}
    (hwf : tieWF T h1 h2)
    (ht : tiedIn T l1 l2) :
    tieWF T (h1.insert l1 (some v1)) (h2.insert l2 (some v2)) := by
  refine ⟨hwf.1, ?_, ?_⟩
  · intro la lb hta
    obtain ⟨hm1, hm2⟩ := hwf.2.1 la lb hta
    exact ⟨Finmap.mem_insert.mpr (Or.inr hm1), Finmap.mem_insert.mpr (Or.inr hm2)⟩
  · intro la lb hta
    by_cases hla : la = l1
    · subst hla
      have hlb : lb = l2 := tiedIn_func hta ht
      subst hlb
      constructor <;> intro _
      · exact ⟨v2, by rw [Finmap.lookup_insert]⟩
      · exact ⟨v1, by rw [Finmap.lookup_insert]⟩
    · have hlb : lb ≠ l2 := fun he => hla (hwf.1 la l1 l2 (he ▸ hta) ht)
      have e1 : (h1.insert l1 (some v1)).lookup la = h1.lookup la :=
        Finmap.lookup_insert_of_ne _ hla
      have e2 : (h2.insert l2 (some v2)).lookup lb = h2.lookup lb :=
        Finmap.lookup_insert_of_ne _ hlb
      simp only [live, e1, e2]
      exact hwf.2.2 la lb hta

theorem heap_sat_update {R : CTm × CTm → HPred M} {h1 h2 : Heap} {l1 l2 : Loc}
    {v1 v2 : CTm} :
    (heap_sat_gen (M := M) R h1 h2 ∗ (tied l1 l2 ∗ ▷ (R (v1, v2)))) ⊢
      heap_sat_gen R (h1.insert l1 (some v1)) (h2.insert l2 (some v2)) := by
  refine ex_sep_elim (fun T => ?_)
  refine and_pure_sep_l (fun hwf => ?_)
  intro k hk
  have hperm : ((tieAuth (M := M) T ∗ cellsOf R T h1 h2) ∗ (tied l1 l2 ∗ ▷ (R (v1, v2)))) =
      ((tieAuth (M := M) T ∗ tied l1 l2) ∗ (cellsOf R T h1 h2 ∗ ▷ (R (v1, v2)))) := by
    sep_ac
  have ht : tiedIn T l1 l2 := tied_agree (entails_of_eq hperm k hk)
  have hboth : (tieAuth (M := M) T ∗ (cellsOf R T h1 h2 ∗ ▷ (R (v1, v2)))) k := by
    have hperm2 : ((tieAuth (M := M) T ∗ cellsOf R T h1 h2) ∗
        (tied l1 l2 ∗ ▷ (R (v1, v2)))) =
        ((tieAuth (M := M) T ∗ (cellsOf R T h1 h2 ∗ ▷ (R (v1, v2)))) ∗ tied l1 l2) := by
      sep_ac
    exact sep_weaken_r k (entails_of_eq hperm2 k hk)
  refine ⟨T, tieWF_update hwf ht, ?_⟩
  refine sepConj_mono entails_refl (fun k' hk' => ?_) k hboth
  exact cellsOf_update hwf ht (sepConj_and k' hk').1 (sepConj_and k' hk').2

omit [InG M TieF] in
theorem cellsOf_alloc {R : CTm × CTm → HPred M} {T : RAMap Loc (Ag Loc)} {h1 h2 : Heap}
    {l1 l2 : Loc} {v1 v2 : CTm} {k : Knot M}
    (hwf : tieWF T h1 h2)
    (hfresh1 : l1 ∉ h1)
    (hfresh2 : l2 ∉ h2)
    (hk : cellsOf R T h1 h2 k)
    (hlater : (▷ (R (v1, v2))) k) :
    cellsOf R (T.insert l1 (Ag.mk l2))
      (h1.insert l1 (some v1)) (h2.insert l2 (some v2)) k := by
  refine cellsOf_intro (fun la lb w1 w2 hta hr1 hr2 => ?_)
  by_cases hla : la = l1
  · subst hla
    have hlb : lb = l2 := by
      rw [tiedIn, Finmap.lookup_insert] at hta
      injection hta with hta
      exact (Ag_mk_inj hta).symm
    subst hlb
    rw [liveVal, Finmap.lookup_insert] at hr1
    rw [liveVal, Finmap.lookup_insert] at hr2
    injection hr1 with e1; injection e1 with e1
    injection hr2 with e2; injection e2 with e2
    subst e1; subst e2
    exact hlater
  · have hta' : tiedIn T la lb := by
      rw [tiedIn, Finmap.lookup_insert_of_ne _ hla] at hta
      exact hta
    have hlb : lb ≠ l2 := fun he => hfresh2 (he ▸ (hwf.2.1 la lb hta').2)
    rw [liveVal, Finmap.lookup_insert_of_ne _ hla] at hr1
    rw [liveVal, Finmap.lookup_insert_of_ne _ hlb] at hr2
    exact cellsOf_elim hk hta' hr1 hr2

theorem tieWF_alloc {T : RAMap Loc (Ag Loc)} {h1 h2 : Heap} {l1 l2 : Loc} {v1 v2 : CTm}
    (hwf : tieWF T h1 h2)
    (hfresh1 : l1 ∉ h1)
    (hfresh2 : l2 ∉ h2) :
    tieWF (T.insert l1 (Ag.mk l2))
      (h1.insert l1 (some v1)) (h2.insert l2 (some v2)) := by
  have hnew : ∀ lb, tiedIn (T.insert l1 (Ag.mk l2)) l1 lb → lb = l2 := by
    intro lb hlb
    rw [tiedIn, Finmap.lookup_insert] at hlb
    injection hlb with hlb
    exact (Ag_mk_inj hlb).symm
  have hold : ∀ la lb, la ≠ l1 → tiedIn (T.insert l1 (Ag.mk l2)) la lb → tiedIn T la lb := by
    intro la lb hla hta
    rw [tiedIn, Finmap.lookup_insert_of_ne _ hla] at hta
    exact hta
  refine ⟨?_, ?_, ?_⟩
  · intro la la' lb hta hta'
    by_cases hla : la = l1 <;> by_cases hla' : la' = l1
    · rw [hla, hla']
    · subst hla
      have := hnew lb hta
      subst this
      exact absurd (hwf.2.1 la' lb (hold la' lb hla' hta')).2 hfresh2
    · subst hla'
      have := hnew lb hta'
      subst this
      exact absurd (hwf.2.1 la lb (hold la lb hla hta)).2 hfresh2
    · exact hwf.1 la la' lb (hold la lb hla hta) (hold la' lb hla' hta')
  · intro la lb hta
    by_cases hla : la = l1
    · subst hla
      have := hnew lb hta
      subst this
      exact ⟨Finmap.mem_insert.mpr (Or.inl rfl), Finmap.mem_insert.mpr (Or.inl rfl)⟩
    · obtain ⟨hm1, hm2⟩ := hwf.2.1 la lb (hold la lb hla hta)
      exact ⟨Finmap.mem_insert.mpr (Or.inr hm1), Finmap.mem_insert.mpr (Or.inr hm2)⟩
  · intro la lb hta
    by_cases hla : la = l1
    · subst hla
      have := hnew lb hta
      subst this
      constructor <;> intro _
      · exact ⟨v2, by rw [Finmap.lookup_insert]⟩
      · exact ⟨v1, by rw [Finmap.lookup_insert]⟩
    · have hta' : tiedIn T la lb := hold la lb hla hta
      have hlb : lb ≠ l2 := fun he => hfresh2 (he ▸ (hwf.2.1 la lb hta').2)
      have e1 : (h1.insert l1 (some v1)).lookup la = h1.lookup la :=
        Finmap.lookup_insert_of_ne _ hla
      have e2 : (h2.insert l2 (some v2)).lookup lb = h2.lookup lb :=
        Finmap.lookup_insert_of_ne _ hlb
      simp only [live, e1, e2]
      exact hwf.2.2 la lb hta'

theorem heap_sat_alloc {R : CTm × CTm → HPred M} {h1 h2 : Heap} {l1 l2 : Loc}
    {v1 v2 : CTm}
    (hfresh1 : l1 ∉ h1)
    (hfresh2 : l2 ∉ h2) :
    (heap_sat_gen (M := M) R h1 h2 ∗ ▷ (R (v1, v2))) ⊢
      |==> (heap_sat_gen R (h1.insert l1 (some v1)) (h2.insert l2 (some v2)) ∗
        tied l1 l2) := by
  refine ex_sep_elim (fun T => ?_)
  refine and_pure_sep_l (fun hwf => ?_)
  intro k hk
  have hauth : tieAuth (M := M) T k := by
    have hperm : ((tieAuth (M := M) T ∗ cellsOf R T h1 h2) ∗ ▷ (R (v1, v2))) =
        (tieAuth (M := M) T ∗ (cellsOf R T h1 h2 ∗ ▷ (R (v1, v2)))) := by sep_ac
    exact sep_weaken_r k (entails_of_eq hperm k hk)
  have hnone : T.lookup l1 = none := heap_sat_freshK (tieAuth_valid hauth) hwf hfresh1
  have hstep : ((tieAuth (M := M) T ∗ cellsOf R T h1 h2) ∗ ▷ (R (v1, v2))) ⊢
      |==> ((tieAuth (T.insert l1 (Ag.mk l2)) ∗ tied l1 l2) ∗
        (cellsOf R T h1 h2 ∗ ▷ (R (v1, v2)))) := by
    grw [show ((tieAuth (M := M) T ∗ cellsOf R T h1 h2) ∗ ▷ (R (v1, v2))) =
      (tieAuth (M := M) T ∗ (cellsOf R T h1 h2 ∗ ▷ (R (v1, v2)))) from by sep_ac]
    exact entails_trans (sepConj_mono (tieAuth_alloc (l2 := l2) hnone) entails_refl)
      bupd_frame_r
  refine bupd_mono (fun k' hk' => ?_) k (hstep k hk)
  have hperm : ((tieAuth (M := M) (T.insert l1 (Ag.mk l2)) ∗ tied l1 l2) ∗
      (cellsOf R T h1 h2 ∗ ▷ (R (v1, v2)))) =
      ((tieAuth (M := M) (T.insert l1 (Ag.mk l2)) ∗
        (cellsOf R T h1 h2 ∗ ▷ (R (v1, v2)))) ∗ tied l1 l2) := by sep_ac
  refine sepConj_mono (fun k'' hk'' => ?_) entails_refl k' (entails_of_eq hperm k' hk')
  refine ⟨T.insert l1 (Ag.mk l2), tieWF_alloc hwf hfresh1 hfresh2, ?_⟩
  refine sepConj_mono entails_refl (fun k3 h3 => ?_) k'' hk''
  exact cellsOf_alloc hwf hfresh1 hfresh2 (sepConj_and k3 h3).1 (sepConj_and k3 h3).2

end LogRel

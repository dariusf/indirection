module

public import Indirection.ProgramLogic.Logic.Inv
public import Indirection.ProgramLogic.Logic.GhostMask
import Indirection.ProgramLogic.GhostState

public section

open scoped Classical
open scoped SepLogic

namespace Indirection

/-! # Fancy updates and world satisfaction -/

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

/-! ## The update-except-0 modality -/

/-- The update-except-0 modality -/
@[expose] def bupd0 (P : HPred M) : HPred M := |==> (◇ P)

section Bupd0
variable {P Q X : HPred M}

theorem bupd0_intro : P ⊢ bupd0 P := entails_trans HPred.diamond_intro bupd_intro

theorem bupd0_of_bupd : (|==> P) ⊢ bupd0 P := bupd_mono HPred.diamond_intro

@[gcongr]
theorem bupd0_mono (h : P ⊢ Q) : bupd0 P ⊢ bupd0 Q := bupd_mono (HPred.diamond_mono h)

theorem agreeAt_bupd0 {n : ℕ} (h : AgreeAt n P Q) : AgreeAt n (bupd0 P) (bupd0 Q) :=
  agreeAt_bupd (agreeAt_or agreeAt_refl h)

theorem bupd0_bupd : bupd0 (|==> P) ⊢ bupd0 P :=
  entails_trans (bupd_mono diamond_bupd) bupd_trans

theorem bupd0_trans : bupd0 (bupd0 P) ⊢ bupd0 P :=
  entails_trans (bupd0_bupd (P := ◇ P)) (bupd_mono (entails_of_eq HPred.diamond_idem))

theorem bupd0_frame : (Q ∗ bupd0 P) ⊢ bupd0 (Q ∗ P) :=
  entails_trans bupd_frame_l
    (bupd_mono (entails_trans (sepConj_mono HPred.diamond_intro entails_refl) diamond_sepConj))

/-- The main benefit over bupd is we may always assume the level is positive -/
theorem bupd0_extract_level {k : Knot M} (h : bupd0 X k) (hpos : k.level ≠ 0) :
    ∃ k', k'.level = k.level ∧ X k' := by
  obtain ⟨k', hlev, hd⟩ := bupd_extract_level h
  cases hd with
  | inl hl => exact absurd (by rw [← hlev]; exact later_false_iff.mp hl) hpos
  | inr hx => exact ⟨k', hlev, hx⟩

/-- Level must be at least 2 because of the 2 laters -/
theorem bupd_later_bupd0_extract {k : Knot M} {m : ℕ}
    (h : (|==> (▷ (bupd0 X))) k) (hlev : k.level = m + 2) :
    ∃ k', k'.level = m + 1 ∧ X k' := by
  obtain ⟨k1, hlev1, hb0⟩ := bupd_extract_level h
  obtain ⟨⟨n, x⟩, h_valid⟩ := k1
  obtain rfl : n = m + 2 := hlev1.trans hlev
  obtain ⟨k2, hlev2, hX⟩ :=
    bupd0_extract_level (hb0 _ (.single (age_succ x h_valid))) (by simp)
  exact ⟨k2, hlev2, hX⟩

end Bupd0

section Tokens
variable [InG M MaskF]

abbrev ownEn (E : Mask) : HPred M := ownMask γen E
abbrev ownDis (E : Mask) : HPred M := ownMask γdis E

/-- Getting a fresh disabled token -/
theorem ownDis_split_fresh {ι : Loc} {S : List Loc} (hnot : ι ∉ S) :
    ownDis (M := M) (Mask.fresh S) ⊢ (ownDis (Mask.fresh (ι :: S)) ∗ ownDis {ι}) := by
  rw [Mask.fresh_cons]
  exact ownMask_split_singleton (Mask.mem_fresh.mpr hnot)

end Tokens

variable [InG M InvF] [InG M MaskF]

/-- One slot of world satisfaction.
An invariant is either closed (body stored here with disabled token) or open (body is out with whoever opened it, enabled token here). -/
def invSlot (ι : Loc) : HPred M :=
  ((∃ₛ P, ownInvP ι P ∗ ▷ P) ∗ ownDis {ι}) ∨ₕ ownEn {ι}

theorem invSlot_closed {ι : Loc} {P : HPred M} :
    ((ownInvP ι P ∗ ▷ P) ∗ ownDis {ι}) ⊢ invSlot (M := M) ι :=
  (sepConj_mono_l (HPred.ex_intro (f := fun P => ownInvP ι P ∗ (▷ P)) P)).trans
    HPred.or_intro_l

theorem invSlot_open {ι : Loc} : ownEn {ι} ⊢ invSlot (M := M) ι := HPred.or_intro_r

/-- Case on a slot. The frame `X` is kept in both branches
so that a branch can be refuted using a token from the client. -/
theorem invSlot_cases {ι : Loc} {X Y : HPred M}
    (h1 : ∀ Q, (ownInvP ι Q ∗ ▷ Q ∗ ownDis {ι} ∗ X) ⊢ Y)
    (h2 : (ownEn {ι} ∗ X) ⊢ Y) : (invSlot (M := M) ι ∗ X) ⊢ Y := by
  have h1' : (((∃ₛ Q, ownInvP ι Q ∗ ▷ Q) ∗ ownDis {ι}) ∗ X) ⊢ Y :=
    sepConj_assoc_mp.trans (ex_sep_elim fun Q => sepConj_assoc_mp.trans (h1 Q))
  show ((((∃ₛ Q, ownInvP ι Q ∗ ▷ Q) ∗ ownDis {ι}) ∨ₕ ownEn {ι}) ∗ X) ⊢ Y
  refine sepConj_comm_mp.trans ?_
  refine (entails_of_eq sepConj_or_l).trans ?_
  exact HPred.or_elim (sepConj_comm_mp.trans h1') (sepConj_comm_mp.trans h2)

/-- The slots of the names in S -/
def wsatList (S : List Loc) : HPred M := sepAll (S.map invSlot)

theorem wsatList_open {ι : Loc} {S : List Loc} (hS : ι ∈ S) :
    wsatList (M := M) S ⊢ (invSlot ι ∗ (invSlot ι -∗ wsatList S)) :=
  sepAll_mem_open (List.mem_map_of_mem hS)

variable [InG M RegF]

/-- World satisfaction -/
def wsat : HPred M :=
  ∃ₛ S, (regAuth (RASet.ofList S) ∗ ownDis (Mask.fresh S)) ∗ wsatList S

theorem wsat_elim {X Y : HPred M}
    (h : ∀ S, (((regAuth (RASet.ofList S) ∗ ownDis (Mask.fresh S)) ∗ wsatList S) ∗ X) ⊢ Y) :
    (wsat (M := M) ∗ X) ⊢ Y :=
  ex_sep_elim h

theorem wsat_intro {X : HPred M} (S : List Loc)
    (h : X ⊢ ((regAuth (RASet.ofList S) ∗ ownDis (Mask.fresh S)) ∗ wsatList S)) :
    X ⊢ wsat (M := M) :=
  h.trans (HPred.ex_intro
    (f := fun S => (regAuth (RASet.ofList S) ∗ ownDis (Mask.fresh S)) ∗ wsatList S) S)

theorem wsat_acc {ι : Loc} :
    (wsat (M := M) ∗ regFrag ι) ⊢ (invSlot ι ∗ (invSlot ι -∗ wsat)) := by
  refine wsat_elim (M := M) (fun S => ?_)
  sl_perm ((regAuth (M := M) (RASet.ofList S) ∗ regFrag ι) ∗
    (ownDis (Mask.fresh S) ∗ wsatList S))
  refine pure_elim (sep_weaken_r.trans reg_mem) (fun hS => ?_)
  grw [wsatList_open hS]
  sl_perm (invSlot (M := M) ι ∗ ((regAuth (RASet.ofList S) ∗ ownDis (Mask.fresh S)) ∗
    ((invSlot ι -∗ wsatList S) ∗ regFrag ι)))
  refine sepConj_mono entails_refl (wand_intro_r ?_)
  refine wsat_intro S ?_
  simp only [Indirection.Xsimpl.fold_sepConj]
  sl_perm ((regAuth (M := M) (RASet.ofList S) ∗ ownDis (Mask.fresh S)) ∗
    ((invSlot ι ∗ (invSlot ι -∗ wsatList S)) ∗ regFrag ι))
  exact sepConj_mono entails_refl (sep_weaken_r.trans wand_elim_r)

/-! ## The fancy update -/

/-- The fancy update. Changes open invariants from E1 to E2. -/
def fupd (E1 E2 : Mask) (P : HPred M) : HPred M :=
  (wsat ∗ ownEn E1) -∗ bupd0 (wsat ∗ (ownEn E2 ∗ P))

@[inherit_doc] scoped notation:max "|={" E1 "," E2 "}=> " P:max => fupd E1 E2 P
@[inherit_doc] scoped notation:max "|={" E "}=> " P:max => fupd E E P

variable {E E1 E2 E3 : Mask} {P Q X : HPred M}

theorem fupd_of_wand
    (h : (X ∗ (wsat ∗ ownEn E1)) ⊢ bupd0 (wsat ∗ (ownEn E2 ∗ P))) :
    X ⊢ |={E1,E2}=> P :=
  wand_intro_r h

theorem fupd_wand :
    ((|={E1,E2}=> P) ∗ (wsat ∗ ownEn E1)) ⊢ bupd0 (wsat (M := M) ∗ (ownEn E2 ∗ P)) :=
  wand_elim_l

theorem fupd_wand_frame {R : HPred M} :
    ((R ∗ wsat ∗ ownEn E1) ∗ (|={E1,E2}=> P)) ⊢ bupd0 ((R ∗ wsat (M := M) ∗ ownEn E2) ∗ P) := by
  sl_perm R ∗ ((|={E1,E2}=> P) ∗ wsat ∗ ownEn E1)
  grw [sepStar_mono entails_refl fupd_wand]
  exact entails_trans bupd0_frame (bupd0_mono (entails_of_eq (by sep_ac)))

theorem bupd_fupd : (|==> P) ⊢ |={E}=> P := by
  refine fupd_of_wand (bupd_frame_r.trans (bupd_mono ?_))
  exact (show (P ∗ (wsat ∗ ownEn E)) ⊢
    (wsat (M := M) ∗ (ownEn E ∗ P)) from entails_of_eq (by sep_ac)).trans HPred.diamond_intro

theorem fupd_intro : P ⊢ |={E}=> P := bupd_intro.trans bupd_fupd

@[gcongr]
theorem fupd_mono (h : P ⊢ Q) : (|={E1,E2}=> P) ⊢ |={E1,E2}=> Q :=
  wand_mono entails_refl (bupd_mono (HPred.diamond_mono
    (sepConj_mono entails_refl (sepConj_mono entails_refl h))))

theorem fupd_trans : (|={E1,E2}=> |={E2,E3}=> P) ⊢ |={E1,E3}=> P := by
  have hstep : (wsat (M := M) ∗ (ownEn E2 ∗ (|={E2,E3}=> P))) ⊢
      bupd0 (wsat ∗ (ownEn E3 ∗ P)) :=
    (show _ ⊢ ((|={E2,E3}=> P) ∗ (wsat (M := M) ∗ ownEn E2))
      from entails_of_eq (by sep_ac)).trans fupd_wand
  exact fupd_of_wand (fupd_wand.trans ((bupd0_mono hstep).trans bupd0_trans))

theorem fupd_frame_r : ((|={E1,E2}=> P) ∗ Q) ⊢ |={E1,E2}=> (P ∗ Q) := by
  refine fupd_of_wand ((show (((|={E1,E2}=> P) ∗ Q) ∗ (wsat ∗ ownEn E1)) ⊢
    (((|={E1,E2}=> P) ∗ (wsat (M := M) ∗ ownEn E1)) ∗ Q) from entails_of_eq (by sep_ac)).trans ?_)
  refine (sepConj_mono fupd_wand entails_refl).trans ?_
  refine bupd_frame_r.trans ?_
  refine bupd_mono ?_
  refine (sepConj_mono entails_refl HPred.diamond_intro).trans ?_
  refine diamond_sepConj.trans ?_
  exact HPred.diamond_mono (entails_of_eq (by sep_ac))

theorem fupd_frame_l : (Q ∗ (|={E1,E2}=> P)) ⊢ |={E1,E2}=> (Q ∗ P) := by
  refine (entails_of_eq sepConj_comm).trans ?_
  refine fupd_frame_r.trans ?_
  exact fupd_mono (entails_of_eq sepConj_comm)

theorem fupd_mask_frame (hd1 : Mask.Disj E1 E) (hd2 : Mask.Disj E2 E) :
    (|={E1,E2}=> P) ⊢ |={E1 ∪ E, E2 ∪ E}=> P := by
  refine fupd_of_wand ?_
  refine (sepConj_mono entails_refl
    (sepConj_mono entails_refl (ownMask_split hd1))).trans ?_
  refine (show ((|={E1,E2}=> P) ∗ (wsat ∗ (ownEn E1 ∗ ownEn E))) ⊢
    (((|={E1,E2}=> P) ∗ (wsat (M := M) ∗ ownEn E1)) ∗ ownEn E)
    from entails_of_eq (by sep_ac)).trans ?_
  refine (sepConj_mono fupd_wand entails_refl).trans ?_
  refine bupd_frame_r.trans ?_
  refine bupd_mono ?_
  refine (sepConj_mono entails_refl HPred.diamond_intro).trans ?_
  refine diamond_sepConj.trans ?_
  refine HPred.diamond_mono ?_
  refine (show ((wsat (M := M) ∗ (ownEn E2 ∗ P)) ∗ ownEn E) ⊢
    (wsat ∗ ((ownEn E2 ∗ ownEn E) ∗ P)) from entails_of_eq (by sep_ac)).trans ?_
  exact sepConj_mono entails_refl (sepConj_mono (ownMask_combine hd2) entails_refl)

/-- Mask weakening (adding things) -/
theorem fupd_mask_mono (h : ∀ ι, ι ∈ E1 → ι ∈ E2) : (|={E1}=> P) ⊢ |={E2}=> P := by
  have hd : Mask.Disj E1 (E2 \ E1) := Mask.disj_sdiff_self E1 E2
  have hf := fupd_mask_frame (M := M) (E := E2 \ E1) (P := P) hd hd
  rwa [Mask.union_sdiff_of_subset h] at hf

theorem fupd_elim (h : Q ⊢ |={E2,E3}=> P) : (|={E1,E2}=> Q) ⊢ |={E1,E3}=> P :=
  (fupd_mono h).trans fupd_trans

theorem fupd_diamond : (◇ P) ⊢ |={E}=> P := by
  refine fupd_of_wand ?_
  refine (sepConj_mono entails_refl HPred.diamond_intro).trans ?_
  refine diamond_sepConj.trans ?_
  exact (HPred.diamond_mono (entails_of_eq (by sep_ac))).trans bupd_intro

theorem fupd_timeless [Timeless P] : (▷ P) ⊢ |={E}=> P :=
  (later_timeless P).trans fupd_diamond

theorem fupd_intro_mask (h : ∀ ι, ι ∈ E2 → ι ∈ E1) :
    (emp : HPred M) ⊢ |={E1,E2}=> |={E2,E1}=> emp := by
  have hd : Mask.Disj E2 (E1 \ E2) := Mask.disj_sdiff_self E2 E1
  have hE : E2 ∪ (E1 \ E2) = E1 := Mask.union_sdiff_of_subset h
  have hc := ownMask_combine (M := M) (γ := γen) hd
  have hs := ownMask_split (M := M) (γ := γen) hd
  rw [hE] at hc hs
  have hclose : ownEn (M := M) (E1 \ E2) ⊢ |={E2,E1}=> emp := by
    refine fupd_of_wand ?_
    refine entails_trans ?_ (HPred.diamond_intro.trans bupd_intro)
    refine (show (ownEn (E1 \ E2) ∗ (wsat ∗ ownEn E2)) ⊢
      (wsat (M := M) ∗ (ownEn E2 ∗ ownEn (E1 \ E2))) from entails_of_eq (by sep_ac)).trans ?_
    exact sepConj_mono entails_refl (hc.trans sepConj_emp_r_mpr)
  refine fupd_of_wand ?_
  refine entails_trans ?_ (HPred.diamond_intro.trans bupd_intro)
  refine sep_weaken_l.trans ?_
  exact sepConj_mono entails_refl (hs.trans (sepConj_mono entails_refl hclose))

/-! ## Opening and closing invariants -/

variable {ι : Loc}

/-- Not used directly; see `ownInv_acc` -/
private theorem ownInv_close (hι : ι ∈ E) :
    (ownInv ι P ∗ ownDis {ι}) ⊢ ((▷ P) -∗ |={E \ {ι}, E}=> emp) := by
  refine wand_intro_r (fupd_of_wand ?_)
  unfold ownInv
  simp only [Indirection.Xsimpl.fold_sepConj]
  sl_perm ((wsat (M := M) ∗ regFrag ι) ∗
    ((ownInvP ι P ∗ (▷ P)) ∗ (ownDis {ι} ∗ ownEn (E \ {ι}))))
  grw [wsat_acc]
  sl_perm (invSlot (M := M) ι ∗ ((invSlot ι -∗ wsat) ∗
    ((ownInvP ι P ∗ (▷ P)) ∗ (ownDis {ι} ∗ ownEn (E \ {ι})))))
  refine invSlot_cases (fun Q => ?_) ?_
  · sl_perm ((ownDis (M := M) {ι} ∗ ownDis {ι}) ∗
      ((ownInvP ι Q ∗ (▷ Q)) ∗
        ((invSlot ι -∗ wsat) ∗ ((ownInvP ι P ∗ (▷ P)) ∗ ownEn (E \ {ι})))))
    exact ownMask_singleton_twice_elim
  · grw [← bupd0_intro]
    sl_perm ((((ownInvP (M := M) ι P ∗ (▷ P)) ∗ ownDis {ι}) ∗ (invSlot ι -∗ wsat)) ∗
      (ownEn (E \ {ι}) ∗ ownEn {ι}))
    refine sepConj_mono ?_ ?_
    · grw [invSlot_closed]
      exact wand_elim_r
    · exact (ownMask_combine_singleton hι).trans sepConj_emp_r_mpr

/-- Invariant access. A name is removed from the mask. We get the body under later, and a wand letting us restore the mask. -/
theorem ownInv_acc (hι : ι ∈ E) :
    ownInv ι P ⊢
      |={E, E \ {ι}}=> ((▷ P) ∗ ((▷ P) -∗ |={E \ {ι}, E}=> emp)) := by
  have hsplit : ownInv (M := M) ι P ⊢ ((ownInvP ι P ∗ regFrag ι) ∗ ownInv ι P) :=
    ownInv_dup
  grw [hsplit]
  refine fupd_of_wand ?_
  grw [show ownEn (M := M) E ⊢ (ownEn (E \ {ι}) ∗ ownEn {ι})
    from ownMask_split_singleton hι]
  sl_perm ((wsat (M := M) ∗ regFrag ι) ∗
    (ownInvP ι P ∗ (ownInv ι P ∗ (ownEn (E \ {ι}) ∗ ownEn {ι}))))
  grw [wsat_acc]
  sl_perm (invSlot (M := M) ι ∗ ((invSlot ι -∗ wsat) ∗
    (ownInvP ι P ∗ (ownInv ι P ∗ (ownEn (E \ {ι}) ∗ ownEn {ι})))))
  refine invSlot_cases (fun Q => ?_) ?_
  · sl_perm ((ownInvP (M := M) ι P ∗ (ownInvP ι Q ∗ (▷ Q))) ∗
      (ownDis {ι} ∗ ((invSlot ι -∗ wsat) ∗
        (ownInv ι P ∗ (ownEn (E \ {ι}) ∗ ownEn {ι})))))
    grw [ownInvP_agree_later]
    grw [← bupd0_intro]
    sl_perm ((ownEn (M := M) {ι} ∗ (invSlot ι -∗ wsat)) ∗
      (ownEn (E \ {ι}) ∗ ((▷ P) ∗ ((ownInv ι P ∗ ownDis {ι}) ∗ ownInvP ι P))))
    refine sepConj_mono ((sepConj_mono invSlot_open entails_refl).trans wand_elim_r) ?_
    refine sepConj_mono entails_refl (sepConj_mono entails_refl ?_)
    exact sep_weaken_r.trans (ownInv_close hι)
  · sl_perm ((ownEn (M := M) {ι} ∗ ownEn {ι}) ∗
      ((invSlot ι -∗ wsat) ∗ (ownInvP ι P ∗ (ownInv ι P ∗ ownEn (E \ {ι})))))
    exact ownMask_singleton_twice_elim

/-- Invariant allocation -/
theorem ownInv_alloc_fresh (F : Finset Loc) :
    (▷ P) ⊢ |={E}=> (∃ₛ ι, ⌜ι ∉ F⌝ ∗ ownInv (M := M) ι P) := by
  refine fupd_of_wand ?_
  refine (show ((▷ P) ∗ (wsat (M := M) ∗ ownEn E)) ⊢
    (wsat ∗ ((▷ P) ∗ ownEn E)) from entails_of_eq (by sep_ac)).trans ?_
  refine wsat_elim (M := M) (fun S => ?_)
  sl_perm (((▷ P) ∗
    (((regAuth (M := M) (RASet.ofList S) ∗ ownDis (Mask.fresh S)) ∗ wsatList S) ∗
      ownEn E)))
  refine (sepConj_mono (ownInvP_alloc ((RASet.ofList S).keys ∪ F)) entails_refl).trans ?_
  refine bupd_frame_r.trans ?_
  refine (bupd_mono (entails_of_eq sepConj_ex_r)).trans ?_
  refine entails_trans ?_ bupd_trans
  refine bupd_mono (HPred.ex_elim (fun ι => ?_))
  refine entails_trans sepConj_assoc_mp (sepConj_pure_elim_l (fun hι => ?_))
  simp only [Indirection.Xsimpl.fold_sepConj]
  rw [Finset.mem_union, not_or] at hι
  have hfresh : (RASet.ofList S).lookup ι = none :=
    Finmap.lookup_eq_none.mpr (fun hmem => hι.1 (Finmap.mem_keys.mpr hmem))
  have hnot : ι ∉ S := fun hm => RASet.lookup_ofList_ne_none.mpr hm hfresh
  sl_perm ((regAuth (M := M) (RASet.ofList S) ∗
    (((▷ P) ∗ (ownInvP ι P ∗ ownInvP ι P)) ∗
      ((ownDis (Mask.fresh S) ∗ wsatList S) ∗ ownEn E))))
  have hreg : regAuth (M := M) (RASet.ofList S) ⊢
      |==> (regAuth (RASet.ofList (ι :: S)) ∗ regFrag ι) := regAuth_alloc hfresh
  grw [← bupd_trans, hreg]
  refine bupd_frame_r.trans ?_
  refine bupd_mono ?_
  simp only [Indirection.Xsimpl.fold_sepConj]
  grw [ownDis_split_fresh hnot]
  sl_perm ((((regAuth (M := M) (RASet.ofList (ι :: S)) ∗ ownDis (Mask.fresh (ι :: S))) ∗
      (((ownInvP ι P ∗ (▷ P)) ∗ ownDis {ι}) ∗ wsatList S)) ∗
     (ownEn E ∗ (ownInvP ι P ∗ regFrag ι))))
  grw [← bupd_intro, ← HPred.diamond_intro]
  refine sepConj_mono ?_ ?_
  · refine wsat_intro (ι :: S) (sepConj_mono entails_refl ?_)
    exact sepConj_mono invSlot_closed entails_refl
  · exact sepConj_mono entails_refl ((sepConj_pure_intro_l hι.2 entails_refl).trans
      (HPred.ex_intro (f := fun ι => ⌜ι ∉ F⌝ ∗ ownInv ι P) ι))

theorem ownInv_alloc : (▷ P) ⊢ |={E}=> (∃ₛ ι, ownInv (M := M) ι P) :=
  (ownInv_alloc_fresh ∅).trans (fupd_mono (HPred.ex_elim fun ι =>
    sep_weaken_l.trans (HPred.ex_intro (f := fun ι => ownInv ι P) ι)))

end Indirection

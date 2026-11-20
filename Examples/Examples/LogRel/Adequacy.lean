import Examples.LogRel.Rel
import Examples.LogRel.Steps

open scoped Classical
open scoped SepLogic
open Indirection
open Indirection.Generic hiding RawPredAt RawKnot Knot HPred
open Autosubst2

namespace LogRel

def obs_approx (c1 c2 : Cfg) : Prop := terminates c1 → terminates c2

def obs_equiv (c1 c2 : Cfg) : Prop := obs_approx c1 c2 ∧ obs_approx c2 c1

section Adequacy

variable {M : Type → Type} [∀ P, RA (M P)] [RAFunctor M]

theorem exists_aged {k : Knot M} (h : 0 < k.level) :
    ∃ k' : Knot M, age k k' ∧ k'.level + 1 = k.level := by
  obtain ⟨⟨n, φ⟩, hv⟩ := k
  cases n with
  | zero => simp at h
  | succ n => exact ⟨_, age_succ φ hv, rfl⟩

theorem L_rel_nterminates :
    ∀ (m : ℕ) (k : Knot M) (c1 c2 : Cfg),
      m ≤ k.level → L_rel (c1, c2) k → n_terminates m c1 → terminates c2 := by
  intro m
  induction m with
  | zero =>
    intro k c1 c2 _ h hterm
    obtain ⟨v, hv, heq⟩ := nterminates_zero hterm
    obtain ⟨hval, _⟩ := L_rel_elim h
    exact hval (by rw [heq]; exact hv)
  | succ m IH =>
    intro k c1 c2 hle h hterm
    obtain ⟨c1', hstep, hterm'⟩ := nterminates_succ hterm
    obtain ⟨_, hs⟩ := L_rel_elim h
    obtain ⟨k1, hlev1, hb⟩ := bupd_extract_level (hs c1' hstep)
    have hpos : 0 < k1.level := by omega
    obtain ⟨k2, hage, hlvl⟩ := exists_aged hpos
    exact IH k2 c1' c2 (by omega) (hb k2 (Plus.single hage)) hterm'

theorem L_rel_adequacy {c1 c2 : Cfg} (h : ∀ k : Knot M, L_rel (c1, c2) k) :
    obs_approx c1 c2 := by
  intro hterm
  obtain ⟨n, hn⟩ := terminates_impl_nterminates hterm
  exact L_rel_nterminates n (Knot.mk' (n := n) (URA.unit : GHeap M (RawPredAt M n)) URA.unit_valid)
    c1 c2 (Nat.le_refl n) (h _) hn

theorem O_rel_adequacy {c1 c2 : Cfg} (h : ∀ k : Knot M, O_rel c1 c2 k) : obs_equiv c1 c2 :=
  ⟨L_rel_adequacy (fun k => (h k).1), L_rel_adequacy (fun k => (h k).2)⟩

def l_rel (M : Type → Type) [∀ P, RA (M P)] [RAFunctor M] (c1 c2 : Cfg) : Prop :=
  ∀ k : Knot M, L_rel (c1, c2) k

def o_rel (M : Type → Type) [∀ P, RA (M P)] [RAFunctor M] (c1 c2 : Cfg) : Prop :=
  ∀ k : Knot M, O_rel c1 c2 k

theorem o_rel_alt {c1 c2 : Cfg} : o_rel M c1 c2 ↔ l_rel M c1 c2 ∧ l_rel M c2 c1 := by
  constructor
  · intro h; exact ⟨fun k => (h k).1, fun k => (h k).2⟩
  · intro ⟨h1, h2⟩ k; exact ⟨h1 k, h2 k⟩

theorem Transitive_l_rel {x y z : Cfg}
    (hxy : l_rel M x y)
    (hyz : l_rel M y z) :
    l_rel M x z := by
  have ht : terminates y → terminates z := by
    intro hty
    obtain ⟨n1, hn1⟩ := terminates_impl_nterminates hty
    exact L_rel_nterminates n1
      (Knot.mk' (n := n1) (URA.unit : GHeap M (RawPredAt M n1)) URA.unit_valid) y z
      (Nat.le_refl n1) (hyz _) hn1
  exact fun k => L_rel_mono_r_elim (L_rel_mono_r ht k trivial) (hxy k)

theorem o_rel_refl_val {h : Heap} {w : CTm} (hw : IsValue w) : o_rel M (h, w) (h, w) :=
  fun k => (O_rel_refl_val hw) k trivial

theorem o_rel_symm {c1 c2 : Cfg} (h : o_rel M c1 c2) : o_rel M c2 c1 := by
  rw [o_rel_alt] at h ⊢; exact ⟨h.2, h.1⟩

theorem Transitive_o_rel {x y z : Cfg}
    (hxy : o_rel M x y)
    (hyz : o_rel M y z) :
    o_rel M x z := by
  rw [o_rel_alt] at hxy hyz ⊢
  exact ⟨Transitive_l_rel hxy.1 hyz.1, Transitive_l_rel hyz.2 hxy.2⟩

end Adequacy

end LogRel

import Examples.LogRel.Op

namespace LogRel

open Autosubst2

abbrev CfgS := Heap × CTm

inductive nsteps : Nat → CfgS → CfgS → Prop where
  | zero {c} : nsteps 0 c c
  | succ {n c1 c2 c3} : contextual_step c1 c2 → nsteps n c2 c3 → nsteps (n + 1) c1 c3

def n_terminates (n : Nat) (c : CfgS) : Prop :=
  ∃ h v, IsValue v ∧ nsteps n c (h, v)

theorem nterminates_zero {c : CfgS} (h : n_terminates 0 c) :
    ∃ v, IsValue v ∧ c.2 = v := by
  obtain ⟨h0, v, hv, hs⟩ := h
  cases hs
  exact ⟨v, hv, rfl⟩

theorem nterminates_succ {n : Nat} {c : CfgS} (h : n_terminates (n + 1) c) :
    ∃ c', contextual_step c c' ∧ n_terminates n c' := by
  obtain ⟨h0, v, hv, hs⟩ := h
  cases hs with
  | succ hstep hrest => exact ⟨_, hstep, h0, v, hv, hrest⟩

theorem nsteps_tail {n c1 c2 c3} (h : nsteps n c1 c2) (s : contextual_step c2 c3) :
    nsteps (n + 1) c1 c3 := by
  induction h with
  | zero => exact .succ s .zero
  | succ hstep _ ih => exact .succ hstep (ih s)

theorem nsteps_of_rtc {c c' : CfgS} (h : Relation.ReflTransGen contextual_step c c') :
    ∃ n, nsteps n c c' := by
  induction h with
  | refl => exact ⟨0, .zero⟩
  | tail _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, nsteps_tail hn hbc⟩

theorem terminates_impl_nterminates {c : CfgS} (h : terminates c) :
    ∃ n, n_terminates n c := by
  obtain ⟨h0, v, hv, hbig⟩ := h
  obtain ⟨n, hn⟩ := nsteps_of_rtc hbig
  exact ⟨n, h0, v, hv, hn⟩

end LogRel

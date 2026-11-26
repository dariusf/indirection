module

public import Indirection.ProgramLogic.RA.Sum
public import Indirection.ProgramLogic.RA.Ex
public import Indirection.ProgramLogic.RA.Ag

@[expose] public section

namespace Indirection

/-! ## aka the oneshot RA -/

def SFtok : Type := RASum (Ex Unit) (Ag Unit)

instance instSFtokRA : RA SFtok := inferInstanceAs (RA (RASum (Ex Unit) (Ag Unit)))

namespace SFtok

def s : SFtok := RASum.inl (Ex.ex ())

def f : SFtok := RASum.inr (Ag.mk ())

theorem f_valid : RA.valid f := by
  exact Ag.valid_mk ()

theorem f_dup : (f ⬝ f) = f := by
  exact congrArg RASum.inr (Ag.idem ())

theorem s_f_not_valid : ¬ RA.valid (s ⬝ f) := by
  intro h
  exact h

theorem s_s_not_valid : ¬ RA.valid (s ⬝ s) := by
  intro h
  exact h

theorem s_update : s ~~> (· = f) := by
  apply RASum.inl_update_inr
  · intro c h
    exact h
  · exact Ag.valid_mk ()

end SFtok

end Indirection

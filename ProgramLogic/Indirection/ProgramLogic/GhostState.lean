module

public import Indirection.ProgramLogic.Logic.Own
public import Indirection.ProgramLogic.Logic.DisjMask
import Indirection.ProgramLogic.RA.Ag
import Indirection.ProgramLogic.RA.AuthMap
public import Indirection.ProgramLogic.RA.AuthSet
import Indirection.ProgramLogic.RA.Frac

public section

namespace Indirection

/-! ## Ghost state type and ghost names -/

abbrev MapF (A : Type) [RA A] : Type → Type := ConstRA (AuthMap Loc A)
abbrev SetF : Type → Type := ConstRA (AuthSet Loc)

abbrev InvF : Type → Type := Ag
abbrev HeapF (V : Type) : Type → Type := MapF (Ex V)
abbrev RegF : Type → Type := SetF
abbrev MaskF : Type → Type := ConstRA DisjMask

abbrev BaseCell (V : Type) : Type → Type := RASumF InvF (RASumF (HeapF V) (RASumF RegF MaskF))

-- Must be distinct
def γheap : Loc := 0
def γreg : Loc := 2
def γen : Loc := 4
def γdis : Loc := 6

end Indirection

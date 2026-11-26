module

public import Indirection.Base.RA

public section

namespace Indirection

universe u v

def RA.prodPcore {α : Type u} {β : Type v} [RA α] [RA β] (a : α × β) : Option (α × β) :=
  match RA.pcore a.1, RA.pcore a.2 with
  | some c1, some c2 => some (c1, c2)
  | _, _ => none

instance instProdRA {α : Type u} {β : Type v} [RA α] [RA β] : RA (α × β) where
  op a b := (a.1 ⬝ b.1, a.2 ⬝ b.2)
  valid a := RA.valid a.1 ∧ RA.valid a.2
  pcore := RA.prodPcore
  op_comm a b := Prod.ext (RA.op_comm _ _) (RA.op_comm _ _)
  op_assoc a b c := Prod.ext (RA.op_assoc _ _ _) (RA.op_assoc _ _ _)
  valid_op_left a b h := ⟨RA.valid_op_left _ _ h.1, RA.valid_op_left _ _ h.2⟩
  pcore_op a c hc := by
    simp only [RA.prodPcore] at hc
    revert hc
    cases h1 : RA.pcore a.1 <;> cases h2 : RA.pcore a.2 <;> intro hc <;>
      simp_all only [reduceCtorEq, Option.some.injEq]
    subst hc
    exact Prod.ext (RA.pcore_op _ _ h1) (RA.pcore_op _ _ h2)
  pcore_idem a c hc := by
    simp only [RA.prodPcore] at hc
    revert hc
    cases h1 : RA.pcore a.1 <;> cases h2 : RA.pcore a.2 <;> intro hc <;>
      simp_all only [reduceCtorEq, Option.some.injEq]
    subst hc
    show RA.prodPcore _ = _
    simp only [RA.prodPcore, RA.pcore_idem _ _ h1, RA.pcore_idem _ _ h2]
  pcore_mono a c ca hc := by
    simp only [RA.prodPcore] at hc
    revert hc
    cases h1 : RA.pcore a.1 <;> cases h2 : RA.pcore a.2 <;> intro hc <;>
      simp_all only [reduceCtorEq, Option.some.injEq]
    subst hc
    obtain ⟨cb1, hcb1, hab1⟩ := RA.pcore_mono a.1 c.1 _ h1
    obtain ⟨cb2, hcb2, hab2⟩ := RA.pcore_mono a.2 c.2 _ h2
    refine ⟨(cb1, cb2), ?_, Prod.ext hab1 hab2⟩
    show RA.prodPcore _ = some (cb1, cb2)
    simp only [RA.prodPcore, hcb1, hcb2]

end Indirection

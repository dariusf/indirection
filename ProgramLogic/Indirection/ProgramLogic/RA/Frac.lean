module

import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Indirection.Base.RA

public section

namespace Indirection

/-! ## The fraction RA -/

/-- A positive rational -/
structure Frac where
  q : ℚ
  pos : 0 < q

namespace Frac

@[ext] theorem ext {a b : Frac} (h : a.q = b.q) : a = b := by
  cases a; cases b; cases h; rfl

def mk' (r : ℚ) (h : 0 < r) : Frac := ⟨r, h⟩

def one : Frac := ⟨1, by norm_num⟩

def op (a b : Frac) : Frac := ⟨a.q + b.q, by have := a.pos; have := b.pos; linarith⟩

def valid (a : Frac) : Prop := a.q ≤ 1

end Frac

instance instFracRA : RA Frac where
  op := Frac.op
  valid := Frac.valid
  pcore _ := none
  op_comm a b := by apply Frac.ext; show a.q + b.q = b.q + a.q; ring
  op_assoc a b c := by apply Frac.ext; show (a.q + b.q) + c.q = a.q + (b.q + c.q); ring
  valid_op_left a b h := by
    show a.q ≤ 1
    have hb := b.pos
    have : a.q + b.q ≤ 1 := h
    linarith
  pcore_op a c hc := by simp at hc
  pcore_idem a c hc := by simp at hc
  pcore_mono a c ca hc := by simp at hc

def half : Frac := Frac.mk' (1/2) (by norm_num)

namespace Frac

theorem half_add_half : half ⬝ half = Frac.one := by
  apply Frac.ext; show (1:ℚ)/2 + 1/2 = 1; norm_num

theorem one_op_not_valid (b : Frac) : ¬ RA.valid (Frac.one ⬝ b) := by
  intro h
  have hb := b.pos
  have : (1:ℚ) + b.q ≤ 1 := h
  linarith

end Frac

end Indirection

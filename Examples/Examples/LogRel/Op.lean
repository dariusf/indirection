import Examples.LogRel.Heap
import Mathlib.Logic.Relation

open Autosubst2

namespace LogRel

def IsValueTm (t : CTm) : Prop :=
  (match t with | .lam _ => True | _ => False) ∨ ∃ n, t = .loc n

abbrev IsValue (t : CTm) : Prop := IsValueTm t

@[simp] theorem IsValue_lam (e : Tm 1) : IsValue (.lam e) := Or.inl trivial
@[simp] theorem IsValue_loc (n : Nat) : IsValue (.loc n) := Or.inr ⟨n, rfl⟩
@[simp] theorem IsValue_app (a b : CTm) : ¬ IsValue (.app a b) := by simp [IsValueTm]
@[simp] theorem IsValue_alloc (e : CTm) : ¬ IsValue (.alloc e) := by simp [IsValueTm]
@[simp] theorem IsValue_deref (e : CTm) : ¬ IsValue (.deref e) := by simp [IsValueTm]
@[simp] theorem IsValue_update (a b : CTm) : ¬ IsValue (.update a b) := by simp [IsValueTm]
@[simp] theorem IsValue_free (e : CTm) : ¬ IsValue (.free e) := by simp [IsValueTm]

def unit : CTm := .lam (.var var_zero)

@[simp] theorem IsValue_unit : IsValue unit := by simp [unit]

inductive base_step : Heap × CTm → Heap × CTm → Prop where
  | beta {h} {e : Tm 1} {v : CTm} : IsValue v → base_step (h, .app (.lam e) v) (h, subst0 e v)
  | alloc {h v}    : IsValue v →
      base_step (h, .alloc v) (h.insert (fresh h) (some v), .loc (fresh h))
  | deref {h l v}  : h.lookup l = some (some v) → base_step (h, .deref (.loc l)) (h, v)
  | update {h l v} : live h l → IsValue v →
      base_step (h, .update (.loc l) v) (h.insert l (some v), unit)
  | free {h l}     : live h l →
      base_step (h, .free (.loc l)) (h.insert l none, unit)

inductive Ectx where
  | hole
  | app1 (E : Ectx) (e : CTm)
  | app2 (v : CTm) (hv : IsValue v) (E : Ectx)
  | allocE (E : Ectx)
  | derefE (E : Ectx)
  | update1 (E : Ectx) (e : CTm)
  | update2 (v : CTm) (hv : IsValue v) (E : Ectx)
  | freeE (E : Ectx)

def plug : Ectx → CTm → CTm
  | .hole,         e => e
  | .app1 E e',    e => plug E (.app e e')
  | .app2 v _ E,   e => plug E (.app v e)
  | .allocE E,     e => plug E (.alloc e)
  | .derefE E,     e => plug E (.deref e)
  | .update1 E e', e => plug E (.update e e')
  | .update2 v _ E, e => plug E (.update v e)
  | .freeE E,      e => plug E (.free e)

def ectx_comp (E1 : Ectx) : Ectx → Ectx
  | .hole          => E1
  | .app1 E2 e     => .app1 (ectx_comp E1 E2) e
  | .app2 v hv E2  => .app2 v hv (ectx_comp E1 E2)
  | .allocE E2     => .allocE (ectx_comp E1 E2)
  | .derefE E2     => .derefE (ectx_comp E1 E2)
  | .update1 E2 e  => .update1 (ectx_comp E1 E2) e
  | .update2 v hv E2 => .update2 v hv (ectx_comp E1 E2)
  | .freeE E2      => .freeE (ectx_comp E1 E2)

theorem plug_comp (E1 E2 : Ectx) (e : CTm) :
    plug (ectx_comp E1 E2) e = plug E1 (plug E2 e) := by
  induction E2 generalizing e with
  | hole => rfl
  | app1 E2 e' ih => simp [ectx_comp, plug, ih]
  | app2 v hv E2 ih => simp [ectx_comp, plug, ih]
  | allocE E2 ih => simp [ectx_comp, plug, ih]
  | derefE E2 ih => simp [ectx_comp, plug, ih]
  | update1 E2 e' ih => simp [ectx_comp, plug, ih]
  | update2 v hv E2 ih => simp [ectx_comp, plug, ih]
  | freeE E2 ih => simp [ectx_comp, plug, ih]

def contextual_step (c1 c2 : Heap × CTm) : Prop :=
  ∃ (E : Ectx) (a b : CTm), base_step (c1.1, a) (c2.1, b) ∧ c1.2 = plug E a ∧ c2.2 = plug E b

theorem contextual_step_comp (E0 : Ectx) {h1 h2 : Heap} {e1 e2 : CTm}
    (h : contextual_step (h1, e1) (h2, e2)) :
    contextual_step (h1, plug E0 e1) (h2, plug E0 e2) := by
  obtain ⟨E, a, b, hb, hp1, hp2⟩ := h
  simp only at hp1 hp2
  exact ⟨ectx_comp E0 E, a, b, hb, by rw [hp1, plug_comp], by rw [hp2, plug_comp]⟩

def big_step (c1 c2 : Heap × CTm) : Prop := Relation.ReflTransGen contextual_step c1 c2

def terminates (c : Heap × CTm) : Prop := ∃ h v, IsValue v ∧ big_step c (h, v)

theorem terminates_val {h : Heap} {v : CTm} (hv : IsValue v) : terminates (h, v) :=
  ⟨h, v, hv, Relation.ReflTransGen.refl⟩

theorem plug_val {E : Ectx} {a : CTm} (h : IsValue (plug E a)) : E = Ectx.hole := by
  induction E generalizing a with
  | hole => rfl
  | app1 E e' ih => have := ih (a := Tm.app a e') h; subst this; simp [plug] at h
  | app2 v hv E ih => have := ih (a := Tm.app v a) h; subst this; simp [plug] at h
  | allocE E ih => have := ih (a := Tm.alloc a) h; subst this; simp [plug] at h
  | derefE E ih => have := ih (a := Tm.deref a) h; subst this; simp [plug] at h
  | update1 E e' ih => have := ih (a := Tm.update a e') h; subst this; simp [plug] at h
  | update2 v hv E ih => have := ih (a := Tm.update v a) h; subst this; simp [plug] at h
  | freeE E ih => have := ih (a := Tm.free a) h; subst this; simp [plug] at h

theorem not_contextual_step_val {h h' : Heap} {v e : CTm} (hv : IsValue v) :
    ¬ contextual_step (h, v) (h', e) := by
  rintro ⟨E, a, b, hb, h1, h2⟩
  simp only at h1 h2
  have hE : E = Ectx.hole := plug_val (by rw [← h1]; exact hv)
  subst hE
  simp only [plug] at h1
  subst h1
  cases hb <;> simp at hv

end LogRel

module

public import Indirection.ProgramLogic.RA.Map
import Indirection.ProgramLogic.RA.Ex
public import Indirection.ProgramLogic.RA.Ag
public import Indirection.ProgramLogic.RA.Auth

public section

namespace Indirection

variable {K : Type} [DecidableEq K]

universe u

/-! ## Authoritative maps -/

abbrev AuthMap (K : Type) [DecidableEq K] (α : Type u) [RA α] :=
  Auth (RAMap K α)

namespace AuthMap
variable {α : Type u} [RA α]

instance : Zero (AuthMap K α) := ⟨(none, 0)⟩

end AuthMap

namespace AuthMap
variable {β : Type u}

theorem agree (σ : RAMap K (Ex β)) (l : K) (v : β)
    (h : RA.valid (Auth.auth σ ⬝ Auth.frag (RAMap.single l (Ex.ex v)))) :
    σ.lookup l = some (Ex.ex v) := by
  rw [Auth.valid_eq, Auth.auth_op_frag] at h
  simp only [Auth.valid] at h
  obtain ⟨hvσ, g, hcf⟩ := h
  have hvσl := hvσ l
  rw [hcf, RAMap.op_apply, RAMap.single_same] at hvσl ⊢
  rw [Ex.op_ex_valid_none hvσl, OptionRA.op_none_right]

theorem frag_mem {α : Type u} [RA α] (σ : RAMap K α) (ι : K) (a : α)
    (h : RA.valid (Auth.auth σ ⬝ Auth.frag (RAMap.single ι a))) : σ.lookup ι ≠ none := by
  rw [Auth.valid_eq, Auth.auth_op_frag] at h
  simp only [Auth.valid] at h
  obtain ⟨_, c, hc⟩ := h
  intro hnone
  rw [hc] at hnone
  rw [RAMap.op_apply, RAMap.single_same] at hnone
  cases hci : c.lookup ι <;> rw [hci] at hnone
  · rw [OptionRA.op_none_right] at hnone; exact absurd hnone (by simp)
  · rw [OptionRA.op_some_some] at hnone; exact absurd hnone (by simp)

theorem agree_ag {α : Type u} (σ : RAMap K (Ag α)) (l : K) (v : α)
    (h : RA.valid (Auth.auth σ ⬝ Auth.frag (RAMap.single l (Ag.mk v)))) :
    σ.lookup l = some (Ag.mk v) := by
  rw [Auth.valid_eq, Auth.auth_op_frag] at h
  simp only [Auth.valid] at h
  obtain ⟨hvσ, c, hc⟩ := h
  have hvl := hvσ l
  rw [hc, RAMap.op_apply, RAMap.single_same] at hvl ⊢
  cases hcl : c.lookup l with
  | none => rw [OptionRA.op_none_right]
  | some a =>
    rw [hcl, OptionRA.op_some_some] at hvl
    rw [OptionRA.op_some_some]
    obtain ⟨x, hx⟩ := hvl
    have hunion : ((Ag.mk v).1 ∪ a.1 : Set α) = {x} := hx
    have hvx : v = x := by
      have hmem : v ∈ ({x} : Set α) := hunion ▸ Set.mem_union_left _ rfl
      simpa using hmem
    subst hvx
    exact congrArg some (Subtype.ext hunion)

theorem update (σ : RAMap K (Ex β)) (l : K) (v w : β) :
    (Auth.auth σ ⬝ Auth.frag (RAMap.single l (Ex.ex v))) ~~>
      (· = Auth.auth (σ.insert l (Ex.ex w)) ⬝
            Auth.frag (RAMap.single l (Ex.ex w))) := by
  apply Auth.update
  apply RAMap.localUpdate_insert
  intro x
  apply LocalUpdate.exclusive
  · intro c h
    exact h
  · trivial

theorem alloc_at_gen {α : Type u} [RA α] (σ : RAMap K α) (l : K) (a : α)
    (hl : σ.lookup l = none) (hva : RA.valid a) :
    (Auth.auth σ) ~~>
      (· = Auth.auth (σ.insert l a) ⬝
             Auth.frag (RAMap.single l a)) := by
  exact Auth.update_alloc (RAMap.localUpdate_alloc σ l a hl hva)

theorem alloc_at (σ : RAMap K (Ex β)) (l : K) (v : β)
    (hl : σ.lookup l = none) :
    (Auth.auth σ) ~~>
      (· = Auth.auth (σ.insert l (Ex.ex v)) ⬝
             Auth.frag (RAMap.single l (Ex.ex v))) := by
  exact alloc_at_gen σ l (Ex.ex v) hl trivial

end AuthMap

theorem AuthMap.auth_op_frag_zero {α : Type} [RA α] (σ : RAMap K α) :
    Auth.auth σ ⬝ Auth.frag (0 : RAMap K α) = Auth.auth σ :=
  Auth.auth_op_frag_unit σ


end Indirection

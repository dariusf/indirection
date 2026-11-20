import Examples.LogRel.Op

namespace LogRel

open Autosubst2

inductive rctx where
  | hole
  | app1 (R : rctx) (e : CTm)
  | app2 (v : CTm) (hv : IsValue v) (R : rctx)
  | allocE (R : rctx)
  | derefE (R : rctx)
  | update1 (R : rctx) (e : CTm)
  | update2 (v : CTm) (hv : IsValue v) (R : rctx)
  | freeE (R : rctx)

def rplug : rctx → CTm → CTm
  | .hole,          e => e
  | .app1 R e',     e => .app (rplug R e) e'
  | .app2 v _ R,    e => .app v (rplug R e)
  | .allocE R,      e => .alloc (rplug R e)
  | .derefE R,      e => .deref (rplug R e)
  | .update1 R e',  e => .update (rplug R e) e'
  | .update2 v _ R, e => .update v (rplug R e)
  | .freeE R,       e => .free (rplug R e)

def ectx_comp_rctx1 : Ectx → rctx → Ectx
  | E, .hole           => E
  | E, .app1 R e       => ectx_comp_rctx1 (.app1 E e) R
  | E, .app2 v hv R    => ectx_comp_rctx1 (.app2 v hv E) R
  | E, .allocE R       => ectx_comp_rctx1 (.allocE E) R
  | E, .derefE R       => ectx_comp_rctx1 (.derefE E) R
  | E, .update1 R e    => ectx_comp_rctx1 (.update1 E e) R
  | E, .update2 v hv R => ectx_comp_rctx1 (.update2 v hv E) R
  | E, .freeE R        => ectx_comp_rctx1 (.freeE E) R

def rctx_to_ectx (R : rctx) : Ectx := ectx_comp_rctx1 .hole R

def ectx_comp_rctx2 : Ectx → rctx → rctx
  | .hole,         R => R
  | .app1 E e,     R => ectx_comp_rctx2 E (.app1 R e)
  | .app2 v hv E,  R => ectx_comp_rctx2 E (.app2 v hv R)
  | .allocE E,     R => ectx_comp_rctx2 E (.allocE R)
  | .derefE E,     R => ectx_comp_rctx2 E (.derefE R)
  | .update1 E e,  R => ectx_comp_rctx2 E (.update1 R e)
  | .update2 v hv E, R => ectx_comp_rctx2 E (.update2 v hv R)
  | .freeE E,      R => ectx_comp_rctx2 E (.freeE R)

def ectx_to_rctx (E : Ectx) : rctx := ectx_comp_rctx2 E .hole

theorem ectx_comp_rctx2_correct (E : Ectx) (R : rctx) (e : CTm) :
    rplug (ectx_comp_rctx2 E R) e = plug E (rplug R e) := by
  induction E generalizing R with
  | hole => rfl
  | app1 E e' ih => simp [ectx_comp_rctx2, plug, rplug, ih]
  | app2 v hv E ih => simp [ectx_comp_rctx2, plug, rplug, ih]
  | allocE E ih => simp [ectx_comp_rctx2, plug, rplug, ih]
  | derefE E ih => simp [ectx_comp_rctx2, plug, rplug, ih]
  | update1 E e' ih => simp [ectx_comp_rctx2, plug, rplug, ih]
  | update2 v hv E ih => simp [ectx_comp_rctx2, plug, rplug, ih]
  | freeE E ih => simp [ectx_comp_rctx2, plug, rplug, ih]

theorem ectx_to_rctx_correct (E : Ectx) (e : CTm) :
    rplug (ectx_to_rctx E) e = plug E e := by
  simpa [ectx_to_rctx, rplug] using ectx_comp_rctx2_correct E .hole e

theorem ectx_rctx_bijection_aux (E : Ectx) (R : rctx) :
    ectx_comp_rctx1 .hole (ectx_comp_rctx2 E R) = ectx_comp_rctx1 E R := by
  induction E generalizing R with
  | hole => rfl
  | app1 E e' ih => simp [ectx_comp_rctx2, ectx_comp_rctx1, ih]
  | app2 v hv E ih => simp [ectx_comp_rctx2, ectx_comp_rctx1, ih]
  | allocE E ih => simp [ectx_comp_rctx2, ectx_comp_rctx1, ih]
  | derefE E ih => simp [ectx_comp_rctx2, ectx_comp_rctx1, ih]
  | update1 E e' ih => simp [ectx_comp_rctx2, ectx_comp_rctx1, ih]
  | update2 v hv E ih => simp [ectx_comp_rctx2, ectx_comp_rctx1, ih]
  | freeE E ih => simp [ectx_comp_rctx2, ectx_comp_rctx1, ih]

theorem ectx_rctx_bijection (E : Ectx) :
    rctx_to_ectx (ectx_to_rctx E) = E := by
  simpa [rctx_to_ectx, ectx_to_rctx, ectx_comp_rctx1] using ectx_rctx_bijection_aux E .hole

theorem rplug_eq_val_inv {R : rctx} {e v : CTm} (h : rplug R e = v) (hv : IsValue v) :
    R = rctx.hole ∧ e = v := by
  cases R with
  | hole => exact ⟨rfl, h⟩
  | app1 R e' => subst h; simp only [rplug] at hv; exact absurd hv (by simp)
  | app2 v' hv' R => subst h; simp only [rplug] at hv; exact absurd hv (by simp)
  | allocE R => subst h; simp only [rplug] at hv; exact absurd hv (by simp)
  | derefE R => subst h; simp only [rplug] at hv; exact absurd hv (by simp)
  | update1 R e' => subst h; simp only [rplug] at hv; exact absurd hv (by simp)
  | update2 v' hv' R => subst h; simp only [rplug] at hv; exact absurd hv (by simp)
  | freeE R => subst h; simp only [rplug] at hv; exact absurd hv (by simp)

inductive potential_redex : CTm → Prop where
  | app (v1 v2 : CTm) : IsValue v1 → IsValue v2 → potential_redex (.app v1 v2)
  | alloc (v : CTm) : IsValue v → potential_redex (.alloc v)
  | deref (v : CTm) : IsValue v → potential_redex (.deref v)
  | update (v1 v2 : CTm) : IsValue v1 → IsValue v2 → potential_redex (.update v1 v2)
  | free (v : CTm) : IsValue v → potential_redex (.free v)

theorem not_potential_redex_val {v : CTm} (hv : IsValue v) : ¬ potential_redex v := by
  intro h
  cases h <;> simp at hv

theorem potential_redex_app_inv {e1 e2 : CTm} (h : potential_redex (.app e1 e2)) :
    IsValue e1 ∧ IsValue e2 := by
  cases h with | app _ _ h1 h2 => exact ⟨h1, h2⟩

theorem base_step_potential_redex {h1 h2 : Heap} {e e' : CTm}
    (hb : base_step (h1, e) (h2, e')) : potential_redex e := by
  cases hb with
  | beta hv => exact .app _ _ (by simp) hv
  | alloc hv => exact .alloc _ hv
  | deref _ => exact .deref _ (by simp)
  | update _ hv => exact .update _ _ (by simp) hv
  | free _ => exact .free _ (by simp)

theorem unique_rdecomposition {R1 R2 : rctx} {e1 e2 : CTm}
    (He1 : potential_redex e1) (He2 : potential_redex e2)
    (Heq : rplug R1 e1 = rplug R2 e2) : R1 = R2 ∧ e1 = e2 := by
  induction R1 generalizing R2 with
  | hole =>
      cases R2 with
      | hole => exact ⟨rfl, Heq⟩
      | app1 R2 e' =>
          simp only [rplug] at Heq; rw [Heq] at He1
          obtain ⟨hv2, _⟩ := potential_redex_app_inv He1
          obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R2) (e := e2) rfl hv2
          exact absurd (hev ▸ He2) (not_potential_redex_val hv2)
      | app2 v hv R2 =>
          simp only [rplug] at Heq; rw [Heq] at He1
          obtain ⟨_, hv2⟩ := potential_redex_app_inv He1
          obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R2) (e := e2) rfl hv2
          exact absurd (hev ▸ He2) (not_potential_redex_val hv2)
      | allocE R2 =>
          simp only [rplug] at Heq; rw [Heq] at He1
          cases He1 with | alloc _ hv2 =>
            obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R2) (e := e2) rfl hv2
            exact absurd (hev ▸ He2) (not_potential_redex_val hv2)
      | derefE R2 =>
          simp only [rplug] at Heq; rw [Heq] at He1
          cases He1 with | deref _ hv2 =>
            obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R2) (e := e2) rfl hv2
            exact absurd (hev ▸ He2) (not_potential_redex_val hv2)
      | update1 R2 e' =>
          simp only [rplug] at Heq; rw [Heq] at He1
          cases He1 with | update _ _ hv2 _ =>
            obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R2) (e := e2) rfl hv2
            exact absurd (hev ▸ He2) (not_potential_redex_val hv2)
      | update2 v hv R2 =>
          simp only [rplug] at Heq; rw [Heq] at He1
          cases He1 with | update _ _ _ hv2 =>
            obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R2) (e := e2) rfl hv2
            exact absurd (hev ▸ He2) (not_potential_redex_val hv2)
      | freeE R2 =>
          simp only [rplug] at Heq; rw [Heq] at He1
          cases He1 with | free _ hv2 =>
            obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R2) (e := e2) rfl hv2
            exact absurd (hev ▸ He2) (not_potential_redex_val hv2)
  | app1 R1 e' ih =>
      cases R2 with
      | hole =>
          simp only [rplug] at Heq
          rw [← Heq] at He2
          obtain ⟨hv1, _⟩ := potential_redex_app_inv He2
          obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R1) (e := e1) rfl hv1
          exact absurd (hev ▸ He1) (not_potential_redex_val hv1)
      | app1 R2 e2' =>
          simp only [rplug, Tm.app.injEq] at Heq
          obtain ⟨h1, h2⟩ := Heq
          obtain ⟨hr, he⟩ := ih h1
          exact ⟨by rw [hr, h2], he⟩
      | app2 v hv R2 =>
          simp only [rplug, Tm.app.injEq] at Heq
          obtain ⟨h1, _⟩ := Heq
          obtain ⟨_, hev⟩ := rplug_eq_val_inv h1 hv
          exact absurd (hev ▸ He1) (not_potential_redex_val (hev ▸ hv))
      | _ => simp only [rplug] at Heq; simp at Heq
  | app2 v hv R1 ih =>
      cases R2 with
      | hole =>
          simp only [rplug] at Heq
          rw [← Heq] at He2
          obtain ⟨_, hv2⟩ := potential_redex_app_inv He2
          obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R1) (e := e1) rfl hv2
          exact absurd (hev ▸ He1) (not_potential_redex_val hv2)
      | app1 R2 e2' =>
          simp only [rplug, Tm.app.injEq] at Heq
          obtain ⟨h1, _⟩ := Heq
          obtain ⟨_, hev⟩ := rplug_eq_val_inv h1.symm hv
          exact absurd (hev ▸ He2) (not_potential_redex_val (hev ▸ hv))
      | app2 v' hv' R2 =>
          simp only [rplug, Tm.app.injEq] at Heq
          obtain ⟨h1, h2⟩ := Heq
          obtain ⟨hr, he⟩ := ih h2
          subst hr; subst h1
          exact ⟨rfl, he⟩
      | _ => simp only [rplug] at Heq; simp at Heq
  | allocE R1 ih =>
      cases R2 with
      | hole =>
          simp only [rplug] at Heq; rw [← Heq] at He2
          cases He2 with | alloc _ hv1 =>
            obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R1) (e := e1) rfl hv1
            exact absurd (hev ▸ He1) (not_potential_redex_val hv1)
      | allocE R2 =>
          simp only [rplug, Tm.alloc.injEq] at Heq
          obtain ⟨hr, he⟩ := ih Heq
          exact ⟨by rw [hr], he⟩
      | _ => simp only [rplug] at Heq; simp at Heq
  | derefE R1 ih =>
      cases R2 with
      | hole =>
          simp only [rplug] at Heq; rw [← Heq] at He2
          cases He2 with | deref _ hv1 =>
            obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R1) (e := e1) rfl hv1
            exact absurd (hev ▸ He1) (not_potential_redex_val hv1)
      | derefE R2 =>
          simp only [rplug, Tm.deref.injEq] at Heq
          obtain ⟨hr, he⟩ := ih Heq
          exact ⟨by rw [hr], he⟩
      | _ => simp only [rplug] at Heq; simp at Heq
  | update1 R1 e' ih =>
      cases R2 with
      | hole =>
          simp only [rplug] at Heq
          rw [← Heq] at He2
          cases He2 with
          | update _ _ hv1 _ =>
              obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R1) (e := e1) rfl hv1
              exact absurd (hev ▸ He1) (not_potential_redex_val hv1)
      | update1 R2 e2' =>
          simp only [rplug, Tm.update.injEq] at Heq
          obtain ⟨h1, h2⟩ := Heq
          obtain ⟨hr, he⟩ := ih h1
          exact ⟨by rw [hr, h2], he⟩
      | update2 v hv R2 =>
          simp only [rplug, Tm.update.injEq] at Heq
          obtain ⟨h1, _⟩ := Heq
          obtain ⟨_, hev⟩ := rplug_eq_val_inv h1 hv
          exact absurd (hev ▸ He1) (not_potential_redex_val (hev ▸ hv))
      | _ => simp only [rplug] at Heq; simp at Heq
  | update2 v hv R1 ih =>
      cases R2 with
      | hole =>
          simp only [rplug] at Heq
          rw [← Heq] at He2
          cases He2 with
          | update _ _ _ hv2 =>
              obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R1) (e := e1) rfl hv2
              exact absurd (hev ▸ He1) (not_potential_redex_val hv2)
      | update1 R2 e2' =>
          simp only [rplug, Tm.update.injEq] at Heq
          obtain ⟨h1, _⟩ := Heq
          obtain ⟨_, hev⟩ := rplug_eq_val_inv h1.symm hv
          exact absurd (hev ▸ He2) (not_potential_redex_val (hev ▸ hv))
      | update2 v' hv' R2 =>
          simp only [rplug, Tm.update.injEq] at Heq
          obtain ⟨h1, h2⟩ := Heq
          obtain ⟨hr, he⟩ := ih h2
          subst hr; subst h1
          exact ⟨rfl, he⟩
      | _ => simp only [rplug] at Heq; simp at Heq
  | freeE R1 ih =>
      cases R2 with
      | hole =>
          simp only [rplug] at Heq; rw [← Heq] at He2
          cases He2 with | free _ hv1 =>
            obtain ⟨_, hev⟩ := rplug_eq_val_inv (R := R1) (e := e1) rfl hv1
            exact absurd (hev ▸ He1) (not_potential_redex_val hv1)
      | freeE R2 =>
          simp only [rplug, Tm.free.injEq] at Heq
          obtain ⟨hr, he⟩ := ih Heq
          exact ⟨by rw [hr], he⟩
      | _ => simp only [rplug] at Heq; simp at Heq

theorem unique_decomposition {E1 E2 : Ectx} {e1 e2 : CTm}
    (He1 : potential_redex e1) (He2 : potential_redex e2)
    (Heq : plug E1 e1 = plug E2 e2) : E1 = E2 ∧ e1 = e2 := by
  rw [← ectx_to_rctx_correct E1 e1, ← ectx_to_rctx_correct E2 e2] at Heq
  obtain ⟨hr, he⟩ := unique_rdecomposition He1 He2 Heq
  refine ⟨?_, he⟩
  have := congrArg rctx_to_ectx hr
  rwa [ectx_rctx_bijection, ectx_rctx_bijection] at this

theorem base_step_deterministic {h h2 h3 : Heap} {e1 e2 e3 : CTm}
    (hb2 : base_step (h, e1) (h2, e2)) (hb3 : base_step (h, e1) (h3, e3)) :
    h2 = h3 ∧ e2 = e3 := by
  cases hb2 <;> cases hb3 <;> simp_all

theorem contextual_step_deterministic {h h2 h3 : Heap} {e1 e2 e3 : CTm}
    (hs2 : contextual_step (h, e1) (h2, e2)) (hs3 : contextual_step (h, e1) (h3, e3)) :
    h2 = h3 ∧ e2 = e3 := by
  obtain ⟨E2, a2, b2, hb2, h2a, h2b⟩ := hs2
  obtain ⟨E3, a3, b3, hb3, h3a, h3b⟩ := hs3
  simp only at h2a h2b h3a h3b hb2 hb3
  have hpr2 := base_step_potential_redex hb2
  have hpr3 := base_step_potential_redex hb3
  have heq : plug E2 a2 = plug E3 a3 := by rw [← h2a, ← h3a]
  obtain ⟨hE, ha⟩ := unique_decomposition hpr2 hpr3 heq
  subst hE; subst ha
  obtain ⟨hh, hb⟩ := base_step_deterministic hb2 hb3
  subst hb; subst hh
  exact ⟨rfl, by rw [h2b, h3b]⟩

end LogRel

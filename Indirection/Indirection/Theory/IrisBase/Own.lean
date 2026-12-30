module

public import Indirection.Theory.IrisBase.Separation

@[expose] public section

namespace Indirection.Iris

variable {M : Type} [UCMRA M]

def Own (a : M) : UPred M :=
  ⟨fun n x => a ≼{n} x.val,
    fun h hle hn => CMRA.includedN_trans (CMRA.includedN_mono hn h) hle⟩

theorem Own_mono {a b : M}
    (h : a ≼ b) : Own b ⊢ Own a :=
  fun _ _ hk => CMRA.includedN_trans (h.imp fun _ hc => hc ▸ dist_refl _ _) hk

def Valid (a : M) : UPred M :=
  ⟨fun n _ => ✓{n} a, fun h _ hn => CMRA.validN_mono hn h⟩

theorem Own_valid {a : M} :
    Own a ⊢ Valid a := by
  intro n x h
  exact CMRA.validN_of_includedN h x.property

theorem valid_elim {a : M} {φ : Prop}
    (hφ : ∀ n, ✓{n} a → φ) :
    Valid a ⊢ ⌜φ⌝ := by
  intro n x h
  exact hφ _ h

theorem Own_split {a b : M} :
    Own (a ⬝ b) ⊢ Own a ∗ Own b := by
  intro n x h
  exact ⟨a, b, h, UCMRA.includedN_refl _, UCMRA.includedN_refl _⟩

theorem Own_combine {a b : M} :
    Own a ∗ Own b ⊢ Own (a ⬝ b) := by
  intro n x ⟨x1, x2, hx, h1, h2⟩
  have h3 := CMRA.op_monoN_left b h1
  have h4 := CMRA.op_monoN_left x1 h2
  rw [CMRA.op_comm b x1, CMRA.op_comm x2 x1] at h4
  exact CMRA.includedN_trans h3 (CMRA.includedN_trans h4 hx)

theorem Own_op {a b : M} :
    Own (a ⬝ b) = Own a ∗ Own b :=
  UPred.ext fun _ _ => ⟨fun h => Own_split _ _ h, fun h => Own_combine _ _ h⟩

theorem Own_dup {a : M}
    (hidem : a ⬝ a = a) : Own a ⊢ Own a ∗ Own a := by
  intro n x (h : a ≼{n} x.val)
  rw [← hidem] at h
  exact ⟨a, a, h, UCMRA.includedN_refl _, UCMRA.includedN_refl _⟩

theorem Own_unit : (empSep : UPred M) ⊢ Own UCMRA.unit :=
  fun _ x _ => ⟨x.val, (UCMRA.unit_op_left x.val).symm ▸ dist_refl _ _⟩

theorem Own_bupd {a : M} {X : Type}
    {f : X → M}
    (hupd : a ~~> (fun y => ∃ x, y = f x)) :
    Own a ⊢ |==> (∃ₛ x, Own (f x)) := by
  intro n x hk m yf hm hvalid
  obtain ⟨c, hc⟩ : a ≼{m} x.val := CMRA.includedN_mono hm hk
  have hv : ✓{m} (CMRA.opM a (some (c ⬝ yf))) :=
    CMRA.validN_ne (CMRA.dist_op_assoc (dist_refl _ _) hc) hvalid
  obtain ⟨y, ⟨z, rfl⟩, hvy⟩ := hupd m (some (c ⬝ yf)) hv
  have hv2 : ✓{m} (f z ⬝ c ⬝ yf) := by
    rw [CMRA.op_assoc (f z) c yf]
    exact hvy
  exact ⟨f z ⬝ c, hv2, z, c, dist_refl _ _⟩

theorem Own_core {a : M} :
    Own a ⊢ □ Own (UCMRA.core a) := by
  intro n x h
  show UCMRA.core a ≼{n} UCMRA.core x.val
  exact UCMRA.core_includedN h

theorem persistent_Own {a : M}
    (hself : UCMRA.core a = a) : Persistent (Own a) where
  intro := by
    intro n x h
    have hc : UCMRA.core a ≼{n} UCMRA.core x.val :=
      Own_core n x h
    rw [hself] at hc
    exact hc
  elim := persistently_elim

end Indirection.Iris

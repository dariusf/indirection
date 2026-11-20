module

public import Indirection.Base.Rec

@[expose] public section

namespace Indirection.Unary

open Generic

section
variable {M : Type → Type} [∀ P, URA (M P)] [RAFunctor M]

def Contractive (f : HPred M → HPred M) : Prop :=
  ∀ P Q : HPred M, ∀ k : Knot M,
    (∀ k' : Knot M, k'.level < k.level → (P k' ↔ Q k')) →
    ((f P) k ↔ (f Q) k)

def Nonexpansive (f : HPred M → HPred M) : Prop :=
  ∀ P Q : HPred M, ∀ k : Knot M,
    (∀ k' : Knot M, k'.level ≤ k.level → (P k' ↔ Q k')) →
    (f P k ↔ f Q k)

theorem contractive_nonexpansive {f : HPred M → HPred M} (h : Contractive f) :
    Nonexpansive f := by
  intro P Q k heq
  apply h
  intro k' hlt
  exact heq k' (Nat.le_of_lt hlt)

theorem contractive_lift {f : HPred M → HPred M} (h : Contractive f) :
    Indirection.Contractive (fun (g : Unit → HPred M) _ => f (g ())) := by
  intro P Q k heq x
  apply h
  intro k' hl
  exact heq () k' hl

def Rec (f : HPred M → HPred M) (h : Contractive f) : HPred M :=
  fixpoint (fun g _ => f (g ())) (contractive_lift h) ()

theorem Rec_fold_unfold (f : HPred M → HPred M) (h : Contractive f) : Rec f h = f (Rec f h) :=
  congrFun (fixpoint_unfold (fun g _ => f (g ())) (contractive_lift h)) ()

theorem const_contractive (P : HPred M) : Contractive (fun _ : HPred M => P) := by
  intro _ _ _ _; rfl

theorem const_nonexpansive (P : HPred M) : Nonexpansive (fun _ : HPred M => P) := by
  intro _ _ _ _; rfl

theorem later_contractive (f : HPred M → HPred M) (h : Nonexpansive f) :
    Contractive (fun P => ▷ (f P)) := by
  intro P Q k heq
  simp only [HPred.later, box, laterM]
  constructor
  · intro hf k' hl
    apply (h P Q k' ?_).mp (hf k' hl)
    intro k'' hle
    apply heq
    have := laterR_level hl; omega
  · intro hf k' hl
    apply (h P Q k' ?_).mpr (hf k' hl)
    intro k'' hle
    apply heq
    have := laterR_level hl; omega

theorem and_contractive {f g : HPred M → HPred M} (hf : Contractive f) (hg : Contractive g) :
    Contractive (fun P => f P ∧ₕ g P) := by
  intro P Q k heq
  simp only [HPred.and]
  exact ⟨fun ⟨hp, hq⟩ => ⟨(hf P Q k heq).mp hp, (hg P Q k heq).mp hq⟩,
         fun ⟨hp, hq⟩ => ⟨(hf P Q k heq).mpr hp, (hg P Q k heq).mpr hq⟩⟩

theorem or_contractive {f g : HPred M → HPred M} (hf : Contractive f) (hg : Contractive g) :
    Contractive (fun P => f P ∨ₕ g P) := by
  intro P Q k heq
  simp only [HPred.or]
  exact ⟨fun h => h.imp (hf P Q k heq).mp (hg P Q k heq).mp,
         fun h => h.imp (hf P Q k heq).mpr (hg P Q k heq).mpr⟩

theorem all_contractive {B : Type} {f : HPred M → B → HPred M}
    (h : ∀ b, Contractive (f · b)) : Contractive (fun P => HPred.all (f P)) := by
  intro P Q k heq
  simp only [HPred.all]
  exact ⟨fun hP b => (h b P Q k heq).mp (hP b),
         fun hQ b => (h b P Q k heq).mpr (hQ b)⟩

theorem ex_contractive {B : Type} {f : HPred M → B → HPred M}
    (h : ∀ b, Contractive (f · b)) : Contractive (fun P => HPred.ex (f P)) := by
  intro P Q k heq
  simp only [HPred.ex]
  exact ⟨fun ⟨b, hb⟩ => ⟨b, (h b P Q k heq).mp hb⟩,
         fun ⟨b, hb⟩ => ⟨b, (h b P Q k heq).mpr hb⟩⟩

end

end Indirection.Unary

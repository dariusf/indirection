module

public import Indirection.Theory.IrisBase.UPred

@[expose] public section

namespace Indirection.Iris

universe u v

variable {M : Type} [UCMRA M]

def UPred.later (P : UPred M) : UPred M :=
  ⟨fun n x => ∀ m (h : m < n), P m (x.le (Nat.le_of_lt h)),
    fun h hle hn m hm => P.mono (h m (Nat.lt_of_lt_of_le hm hn))
      (CMRA.includedN_mono (Nat.le_of_lt hm) hle) (Nat.le_refl m)⟩
scoped prefix:75 "▷ " => UPred.later

def prop (φ : Prop) : UPred M := ⟨fun _ _ => φ, fun h _ _ => h⟩

def Trueₕ : UPred M := prop True
def Falseₕ : UPred M := prop False

def UPred.and (P Q : UPred M) : UPred M :=
  ⟨fun n x => P n x ∧ Q n x,
    fun ⟨hP, hQ⟩ h hn => ⟨P.mono hP h hn, Q.mono hQ h hn⟩⟩

scoped infixl:35 " ∧ₕ " => UPred.and

def UPred.or (P Q : UPred M) : UPred M :=
  ⟨fun n x => P n x ∨ Q n x,
    fun hPQ h hn => hPQ.imp (P.mono · h hn) (Q.mono · h hn)⟩

scoped infixl:30 " ∨ₕ " => UPred.or

def UPred.impl (P Q : UPred M) : UPred M :=
  ⟨fun n x => ∀ m (y : ValidAt M m), x.val ≼{m} y.val → m ≤ n → P m y → Q m y,
    fun h hle hn m y hle2 hm hP =>
      h m y (CMRA.includedN_trans (CMRA.includedN_mono hm hle) hle2) (Nat.le_trans hm hn) hP⟩

scoped infixr:25 " →ₕ " => UPred.impl

def UPred.all {α : Sort u} (f : α → UPred M) : UPred M :=
  ⟨fun n x => ∀ a, f a n x,
    fun h hle hn b => (f b).mono (h b) hle hn⟩

scoped syntax:lead (name := upredForall) "∀ₛ " Lean.explicitBinders ", " term : term

macro_rules
  | `(upredForall| ∀ₛ $xs:explicitBinders, $b:term) =>
      Lean.expandExplicitBinders ``UPred.all xs b

@[app_unexpander UPred.all] meta def unexpandAll : Lean.PrettyPrinter.Unexpander
  | `($(_) fun $x:ident => ∀ₛ $ys:binderIdent*, $body) =>
      `(∀ₛ $x:ident $ys*, $body)
  | `($(_) fun $x:ident => $body) => `(∀ₛ $x:ident, $body)
  | `($(_) fun ($x:ident : $_) => ∀ₛ $ys:binderIdent*, $body) =>
      `(∀ₛ $x:ident $ys*, $body)
  | `($(_) fun ($x:ident : $_) => $body) => `(∀ₛ $x:ident, $body)
  | _ => throw ()

def UPred.ex {α : Sort u} (f : α → UPred M) : UPred M :=
  ⟨fun n x => ∃ a, f a n x,
    fun ⟨b, hb⟩ hle hn => ⟨b, (f b).mono hb hle hn⟩⟩

scoped syntax:lead (name := upredExists) "∃ₛ " Lean.explicitBinders ", " term : term

macro_rules
  | `(upredExists| ∃ₛ $xs:explicitBinders, $b:term) =>
      Lean.expandExplicitBinders ``UPred.ex xs b

@[app_unexpander UPred.ex] meta def unexpandEx : Lean.PrettyPrinter.Unexpander
  | `($(_) fun $x:ident => ∃ₛ $ys:binderIdent*, $body) =>
      `(∃ₛ $x:ident $ys*, $body)
  | `($(_) fun $x:ident => $body) => `(∃ₛ $x:ident, $body)
  | `($(_) fun ($x:ident : $_) => ∃ₛ $ys:binderIdent*, $body) =>
      `(∃ₛ $x:ident $ys*, $body)
  | `($(_) fun ($x:ident : $_) => $body) => `(∃ₛ $x:ident, $body)
  | _ => throw ()

namespace UPred

theorem prop_intro {φ : Prop} {P : UPred M} (hφ : φ) : P ⊢ prop φ :=
  fun _ _ _ => hφ

theorem prop_elim {φ : Prop} {P : UPred M} (h : φ → Trueₕ ⊢ P) : prop φ ⊢ P :=
  fun n x hφ => h hφ n x trivial

theorem true_intro {P : UPred M} : P ⊢ Trueₕ :=
  prop_intro trivial

theorem false_elim {P : UPred M} : Falseₕ ⊢ P :=
  fun _ _ h => h.elim

theorem and_intro {P Q R : UPred M} (h1 : P ⊢ Q) (h2 : P ⊢ R) : P ⊢ Q ∧ₕ R :=
  fun n x hk => ⟨h1 n x hk, h2 n x hk⟩

theorem and_elim_l {P Q : UPred M} : P ∧ₕ Q ⊢ P := fun _ _ hk => hk.1

theorem and_elim_r {P Q : UPred M} : P ∧ₕ Q ⊢ Q := fun _ _ hk => hk.2

theorem and_mono {P1 P2 Q1 Q2 : UPred M}
    (h1 : P1 ⊢ Q1)
    (h2 : P2 ⊢ Q2) :
    P1 ∧ₕ P2 ⊢ Q1 ∧ₕ Q2 :=
  fun n x hk => ⟨h1 n x hk.1, h2 n x hk.2⟩

theorem and_mono_l {P1 P2 Q1 : UPred M} (h : P1 ⊢ Q1) :
    P1 ∧ₕ P2 ⊢ Q1 ∧ₕ P2 :=
  fun n x hk => ⟨h n x hk.1, hk.2⟩

theorem and_mono_r {P1 P2 Q2 : UPred M}
    (h : P2 ⊢ Q2) :
    P1 ∧ₕ P2 ⊢ P1 ∧ₕ Q2 :=
  fun n x hk => ⟨hk.1, h n x hk.2⟩

theorem or_intro_l {P Q : UPred M} :
    P ⊢ P ∨ₕ Q :=
  fun _ _ => Or.inl

theorem or_intro_r {P Q : UPred M} :
    Q ⊢ P ∨ₕ Q :=
  fun _ _ => Or.inr

theorem or_elim {P Q R : UPred M}
    (h1 : P ⊢ R)
    (h2 : Q ⊢ R) :
    P ∨ₕ Q ⊢ R :=
  fun n x hk => hk.elim (h1 n x) (h2 n x)

theorem or_mono {P1 P2 Q1 Q2 : UPred M}
    (h1 : P1 ⊢ Q1)
    (h2 : P2 ⊢ Q2) :
    P1 ∨ₕ P2 ⊢ Q1 ∨ₕ Q2 :=
  fun n x hk => hk.imp (h1 n x) (h2 n x)

theorem or_mono_l {P1 P2 Q1 : UPred M}
    (h : P1 ⊢ Q1) :
    P1 ∨ₕ P2 ⊢ Q1 ∨ₕ P2 :=
  fun n x hk => hk.imp_left (h n x)

theorem or_mono_r {P1 P2 Q2 : UPred M}
    (h : P2 ⊢ Q2) :
    P1 ∨ₕ P2 ⊢ P1 ∨ₕ Q2 :=
  fun n x hk => hk.imp_right (h n x)

theorem impl_intro_r {P Q R : UPred M}
    (h : P ∧ₕ Q ⊢ R) :
    P ⊢ (Q →ₕ R) :=
  fun _ _ hk m y hle hm hk2 => h m y ⟨P.mono hk hle hm, hk2⟩

theorem impl_elim_l {P Q : UPred M} :
    ((P →ₕ Q) ∧ₕ P) ⊢ Q :=
  fun n x hk => hk.1 n x (UCMRA.includedN_refl x.val) (Nat.le_refl n) hk.2

theorem impl_mono {P1 P2 Q1 Q2 : UPred M}
    (h1 : Q1 ⊢ P1)
    (h2 : P2 ⊢ Q2) :
    (P1 →ₕ P2) ⊢ (Q1 →ₕ Q2) :=
  fun _ _ hk m y hle hm hk2 => h2 m y (hk m y hle hm (h1 m y hk2))

theorem impl_mono_l {P1 P2 Q1 : UPred M}
    (h : Q1 ⊢ P1) :
    (P1 →ₕ P2) ⊢ (Q1 →ₕ P2) :=
  impl_mono h entails_refl

theorem impl_mono_r {P1 P2 Q2 : UPred M}
    (h : P2 ⊢ Q2) :
    (P1 →ₕ P2) ⊢ (P1 →ₕ Q2) :=
  impl_mono entails_refl h

theorem all_intro {α : Type} {P : UPred M} {f : α → UPred M}
    (h : ∀ x, P ⊢ f x) :
    P ⊢ ∀ₛ x, f x :=
  fun n x hk a => h a n x hk

theorem all_elim {α : Type} {f : α → UPred M} (x : α) :
    (∀ₛ x, f x) ⊢ f x :=
  fun _ _ hk => hk x

theorem all_mono {α : Type} {f g : α → UPred M}
    (h : ∀ x, f x ⊢ g x) :
    (∀ₛ x, f x) ⊢ ∀ₛ x, g x :=
  fun n x hk a => h a n x (hk a)

theorem ex_intro {α : Sort v} {f : α → UPred M} (x : α) :
    f x ⊢ ∃ₛ x, f x :=
  fun _ _ hk => ⟨x, hk⟩

theorem ex_elim {α : Sort v} {f : α → UPred M} {Q : UPred M}
    (h : ∀ x, f x ⊢ Q) :
    (∃ₛ x, f x) ⊢ Q :=
  fun n x hk => hk.elim fun a => h a n x

theorem ex_mono {α : Sort v} {f g : α → UPred M}
    (h : ∀ x, f x ⊢ g x) :
    (∃ₛ x, f x) ⊢ ∃ₛ x, g x :=
  fun n x hk => hk.elim fun a hk => ⟨a, h a n x hk⟩

theorem later_intro {P : UPred M} : P ⊢ ▷ P :=
  fun _ _ hk _ hm => P.mono_index (Nat.le_of_lt hm) hk

theorem later_mono {P Q : UPred M} (h : P ⊢ Q) : ▷ P ⊢ ▷ Q :=
  fun _ _ hk m hm => h m _ (hk m hm)

theorem later_and {P Q : UPred M} : ▷ (P ∧ₕ Q) = (▷ P ∧ₕ ▷ Q) := by
  apply UPred.ext; intro n x
  constructor
  · intro hk; exact ⟨fun m hm => (hk m hm).1, fun m hm => (hk m hm).2⟩
  · intro hk m hm; exact ⟨hk.1 m hm, hk.2 m hm⟩

theorem later_or {P Q : UPred M} : ▷ (P ∨ₕ Q) = (▷ P ∨ₕ ▷ Q) := by
  apply UPred.ext; intro n x
  constructor
  · intro hk
    cases n with
    | zero =>
      left; intro m hm
      cases hm
    | succ n =>
      cases hk n (Nat.lt_succ_self n) with
      | inl hk1 => exact Or.inl fun m hm => P.mono_index (Nat.le_of_lt_succ hm) hk1
      | inr hk1 => exact Or.inr fun m hm => Q.mono_index (Nat.le_of_lt_succ hm) hk1
  · intro hk m hm
    exact hk.imp (fun hk => hk m hm) (fun hk => hk m hm)

theorem later_all {α : Type} {f : α → UPred M} : ▷ (∀ₛ x, f x) = (∀ₛ x, ▷ f x) := by
  apply UPred.ext; intro n x
  constructor
  · intro hk a m hm; exact hk m hm a
  · intro hk m hm a; exact hk a m hm

theorem later_ex {α : Type} [Inhabited α] {f : α → UPred M} :
    ▷ (∃ₛ x, f x) = (∃ₛ x, ▷ f x) := by
  apply UPred.ext; intro n x
  constructor
  · intro hk
    cases n with
    | zero =>
      exists default; intro m hm
      cases hm
    | succ n =>
      obtain ⟨a, hk1⟩ := hk n (Nat.lt_succ_self n); dsimp at hk1
      exact ⟨a, fun m hm => (f a).mono_index (Nat.le_of_lt_succ hm) hk1⟩
  · rintro ⟨a, hk⟩ m hm; dsimp at hk
    exact ⟨a, hk m hm⟩

theorem goedel_loeb {P Q : UPred M} (h : Q ∧ₕ ▷ P ⊢ P) : Q ⊢ P := by
  intro n x hk
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply h n x
    exact ⟨hk, fun m hm => ih m hm _ (Q.mono_index (Nat.le_of_lt hm) hk)⟩

theorem loeb {P : UPred M} (h : ▷ P ⊢ P) : Trueₕ ⊢ P := by
  apply goedel_loeb
  intro n x ⟨_, h_later⟩
  exact h n x h_later

end UPred

def UPred.except0 (P : UPred M) : UPred M := ▷ Falseₕ ∨ₕ P

scoped prefix:75 "◇ " => UPred.except0

namespace UPred

theorem except0_intro {P : UPred M} : P ⊢ ◇ P := fun _ _ h => Or.inr h

theorem later_false_except0 {P : UPred M} : ▷ Falseₕ ⊢ ◇ P :=
  fun _ _ h => Or.inl h

theorem except0_mono {P Q : UPred M} (h : P ⊢ Q) : ◇ P ⊢ ◇ Q :=
  fun _ _ hk => hk.imp id (h _ _)

theorem except0_idem {P : UPred M} : ◇ ◇ P = ◇ P := by
  apply UPred.ext; intro n x
  exact ⟨fun h => h.elim Or.inl id, fun h => h.imp id Or.inr⟩

theorem except0_later {P : UPred M} : ◇ ▷ P ⊢ ▷ P :=
  fun _ _ hk => hk.elim (later_mono false_elim _ _) id

theorem later_except0 {P : UPred M} : ▷ P ⊢ ◇ ▷ P := except0_intro

theorem except0_and {P Q : UPred M} : (◇ P ∧ₕ ◇ Q) ⊢ ◇ (P ∧ₕ Q) := by
  rintro n x ⟨h1 | h1, h2 | h2⟩
  · exact Or.inl h1
  · exact Or.inl h1
  · exact Or.inl h2
  · exact Or.inr ⟨h1, h2⟩

theorem except0_or {P Q : UPred M} : ◇ (P ∨ₕ Q) = (◇ P ∨ₕ ◇ Q) := by
  apply UPred.ext; intro n x
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rintro ((h | h) | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

end UPred

theorem later_false_iff {n : Nat} {x : ValidAt M n} : (▷ Falseₕ) n x ↔ n = 0 := by
  constructor
  · intro h
    cases n with
    | zero => rfl
    | succ n => exact (h n (Nat.lt_succ_self n)).elim
  · intro h m hm
    exact absurd hm (by omega)

class Timeless (P : UPred M) : Prop where
  timeless : ▷ P ⊢ ◇ P

theorem later_timeless (P : UPred M) [Timeless P] : ▷ P ⊢ ◇ P := Timeless.timeless

instance timeless_prop {φ : Prop} : Timeless (prop φ : UPred M) := ⟨by
  intro n x hk
  cases n with
  | zero => exact Or.inl (fun m hm => absurd hm (by omega))
  | succ n => exact Or.inr (hk n (Nat.lt_succ_self n))⟩

theorem later_timeless_of {P Q : UPred M} [Timeless Q]
    (h : P ⊢ Q) :
    ▷ P ⊢ ◇ Q :=
  Entails.trans (UPred.later_mono h) (later_timeless Q)

instance timeless_and {P1 P2 : UPred M} [Timeless P1] [Timeless P2] :
    Timeless (P1 ∧ₕ P2) :=
  ⟨by
    rw [UPred.later_and]
    exact (UPred.and_mono (later_timeless P1) (later_timeless P2)).trans UPred.except0_and⟩

instance timeless_or {P1 P2 : UPred M} [Timeless P1] [Timeless P2] :
    Timeless (P1 ∨ₕ P2) :=
  ⟨by rw [UPred.later_or, UPred.except0_or]
      exact UPred.or_mono (later_timeless P1) (later_timeless P2)⟩

instance timeless_ex {α : Type} [Inhabited α] {f : α → UPred M} [∀ x, Timeless (f x)] :
    Timeless (∃ₛ x, f x) := by
  constructor
  rw [UPred.later_ex]
  rintro n x ⟨a, hk⟩
  exact UPred.except0_mono (UPred.ex_intro a) n x (later_timeless (f a) n x hk)

instance timeless_all {α : Type} {f : α → UPred M} [∀ x, Timeless (f x)] :
    Timeless (∀ₛ x, f x) := by
  constructor
  rw [UPred.later_all]
  intro n x hk
  cases n with
  | zero => exact Or.inl (fun m hm => absurd hm (by omega))
  | succ n =>
    apply Or.inr; intro a
    cases later_timeless (f a) (n + 1) x (hk a) with
    | inl hl => exact (hl n (Nat.lt_succ_self n)).elim
    | inr h => exact h

end Indirection.Iris

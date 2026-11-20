module

@[expose] public section

namespace Indirection

universe u

variable {α : Type u} {r : α → α → Prop}

inductive Star (r : α → α → Prop) : α → α → Prop
  | refl {a : α} : Star r a a
  | tail {a b c : α} : Star r a b → r b c → Star r a c

inductive Plus (r : α → α → Prop) : α → α → Prop
  | single {a b : α} : r a b → Plus r a b
  | tail {a b c : α} : Plus r a b → r b c → Plus r a c

namespace Star

theorem single {a b : α} (h : r a b) : Star r a b :=
  Star.refl.tail h

theorem trans {a b c : α} (h1 : Star r a b) (h2 : Star r b c) : Star r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ h ih => exact ih.tail h

theorem head {a b c : α} (h1 : r a b) (h2 : Star r b c) : Star r a c :=
  (single h1).trans h2

end Star

namespace Plus

theorem toStar {a b : α} (h : Plus r a b) : Star r a b := by
  induction h with
  | single h => exact Star.single h
  | tail _ h ih => exact ih.tail h

theorem head {a b c : α} (h1 : r a b) (h2 : Star r b c) : Plus r a c := by
  induction h2 with
  | refl => exact single h1
  | tail _ h ih => exact ih.tail h

theorem headDest {a c : α} (h : Plus r a c) : ∃ b, r a b ∧ Star r b c := by
  induction h with
  | single h => exact ⟨_, h, Star.refl⟩
  | tail _ h ih =>
    obtain ⟨b, h1, h2⟩ := ih
    exact ⟨b, h1, h2.tail h⟩

end Plus

end Indirection

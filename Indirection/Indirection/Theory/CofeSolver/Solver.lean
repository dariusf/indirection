module

public import Indirection.Theory.CofeSolver.OFE

@[expose] public section

namespace Indirection.Cofe

instance {α : Type} [OFE α] {n : Nat} : Trans (OFE.dist (α := α) n) (OFE.dist n) (OFE.dist n) :=
  ⟨dist_trans⟩

variable (F : OFunctor)

@[reducible] def approx : Nat → COFEObj
  | 0 => unitObj
  | n + 1 => F.obj (approx n) (approx n)

def shift : (m n : Nat) → (approx F m -n> approx F n)
  | _, 0 => Hom.const ()
  | 0, n + 1 => Hom.const (F.map (shift n 0) (shift 0 n) F.inhabitant)
  | m + 1, n + 1 => F.map (shift n m) (shift m n)
termination_by m n => m + n

theorem shift_succ_succ (m n : Nat) :
    shift F (m + 1) (n + 1) = F.map (shift F n m) (shift F m n) := by
  rw [shift]

theorem shift_zero_succ (n : Nat) (x : approx F 0) :
    shift F 0 (n + 1) x = F.map (shift F n 0) (shift F 0 n) F.inhabitant := by
  rw [shift.eq_2]
  rfl

theorem shift_self : ∀ (n : Nat) (x : approx F n), shift F n n x = x
  | 0, _ => rfl
  | n + 1, x => by
    rw [shift_succ_succ, Hom.ext (g := Hom.id) (shift_self n)]
    exact F.map_id x

theorem shift_shift (b : Nat) : ∀ (a c n : Nat) (x : approx F a),
    n < b ∨ a ≤ b ∨ c ≤ b →
    shift F b c (shift F a b x) ≡{n}≡ shift F a c x := by
  induction b with
  | zero =>
    intro a c n x h
    cases c with
    | zero => exact dist_refl _ _
    | succ c =>
      obtain rfl : a = 0 := by omega
      exact dist_refl _ _
  | succ b ih =>
    intro a c n x h
    cases c with
    | zero => exact dist_refl _ _
    | succ c =>
      cases a with
      | zero =>
        rw [shift_succ_succ, shift_zero_succ, shift_zero_succ, ← F.map_comp]
        apply F.map_contractive
        · intro m hm y
          exact dist_refl _ _
        · intro m hm y
          exact ih 0 c m y (by omega)
      | succ a =>
        rw [shift_succ_succ, shift_succ_succ, shift_succ_succ, ← F.map_comp]
        apply F.map_contractive
        · intro m hm y
          exact ih c a m y (by omega)
        · intro m hm y
          exact ih a c m y (by omega)

structure Tower where
  car : ∀ k, approx F k
  down : ∀ k, shift F (k + 1) k (car (k + 1)) = car k

variable {F} in
theorem Tower.shift_le (t : Tower F) {m n : Nat}
    (h : n ≤ m) :
    shift F m n (t.car m) = t.car n := by
  induction h with
  | refl => exact shift_self F n (t.car n)
  | @step m h ih =>
    rw [← ih, ← t.down m]
    exact eq_of_dist fun j => dist_symm (shift_shift F m _ _ j _ (Or.inr (Or.inr h)))

variable {F} in
theorem Tower.shift_car (t : Tower F) {m n j : Nat}
    (h : j < m) :
    shift F m n (t.car m) ≡{j}≡ t.car n := by
  rw [← t.shift_le (Nat.le_add_right m n), ← t.shift_le (Nat.le_add_left n m)]
  exact shift_shift F m _ _ j _ (by omega)

instance : OFE (Tower F) where
  dist n s t := ∀ k, s.car k ≡{n}≡ t.car k
  dist_refl _ _ _ := dist_refl _ _
  dist_symm h k := dist_symm (h k)
  dist_trans h1 h2 k := dist_trans (h1 k) (h2 k)
  dist_mono h1 h2 k := dist_mono h1 (h2 k)
  eq_of_dist {s t} h := by
    cases s
    cases t
    congr
    exact funext fun k => eq_of_dist fun n => h n k

def proj (k : Nat) : Tower F -n> approx F k := ⟨fun t => t.car k, fun h => h k⟩

instance : COFE (Tower F) where
  compl c := {
    car := fun k => compl (c.map (proj F k))
    down := by
      intro k
      apply eq_of_dist
      intro n
      calc shift F (k + 1) k (compl (c.map (proj F (k + 1))))
        _ ≡{n}≡ shift F (k + 1) k ((c.car n).car (k + 1)) := (shift F (k + 1) k).ne (conv n _)
        _ = (c.car n).car k := (c.car n).down k
        _ ≡{n}≡ compl (c.map (proj F k)) := dist_symm (conv n _) }
  conv n c k := conv n (c.map (proj F k))

@[reducible] def towerObj : COFEObj := ⟨Tower F⟩

def embed (k : Nat) : approx F k -n> towerObj F where
  toFun x := {
    car := fun i => shift F k i x
    down := fun i => eq_of_dist fun n => shift_shift F (i + 1) k i n x (by omega) }
  ne h i := (shift F k i).ne h

def roll : F.obj (towerObj F) (towerObj F) -n> towerObj F where
  toFun x := {
    car := fun
      | 0 => ()
      | k + 1 => F.map (embed F k) (proj F k) x
    down := by
      intro k
      cases k with
      | zero => rfl
      | succ k =>
        have h1 : (embed F (k + 1)).comp (shift F k (k + 1)) = embed F k := by
          apply Hom.ext
          intro y
          exact eq_of_dist fun n i => shift_shift F (k + 1) k i n y (by omega)
        have h2 : (shift F (k + 1) k).comp (proj F (k + 1)) = proj F k :=
          Hom.ext fun t => t.down k
        simp only [shift_succ_succ, ← F.map_comp, h1, h2] }
  ne h k := by
    cases k with
    | zero => exact dist_refl _ _
    | succ k => exact (F.map _ _).ne h

def unrollChain (t : Tower F) : Chain (F.obj (towerObj F) (towerObj F)) where
  car n := F.map (proj F n) (embed F n) (t.car (n + 1))
  cauchy {n i} h := by
    rw [← t.shift_le (Nat.succ_le_succ h), shift_succ_succ, ← F.map_comp]
    apply F.map_contractive
    · intro m hm s
      exact dist_symm (s.shift_car hm)
    · intro m hm y k
      exact dist_symm (shift_shift F n i k m y (Or.inl hm))

def unroll : towerObj F -n> F.obj (towerObj F) (towerObj F) where
  toFun t := compl (unrollChain F t)
  ne {n s t} h :=
    calc compl (unrollChain F s)
      _ ≡{n}≡ (unrollChain F s).car n := conv n _
      _ ≡{n}≡ (unrollChain F t).car n := (F.map _ _).ne (h (n + 1))
      _ ≡{n}≡ compl (unrollChain F t) := dist_symm (conv n _)

theorem unroll_roll (x : F.obj (towerObj F) (towerObj F)) :
    unroll F (roll F x) = x := by
  apply eq_of_dist
  intro n
  have h : ∀ m, m < n → ∀ t, (embed F n).comp (proj F n) t ≡{m}≡ Hom.id t :=
    fun m hm t k => t.shift_car hm
  calc unroll F (roll F x)
    _ ≡{n}≡ F.map (proj F n) (embed F n) (F.map (embed F n) (proj F n) x) := conv n _
    _ = F.map ((embed F n).comp (proj F n)) ((embed F n).comp (proj F n)) x :=
      (F.map_comp _ _ _ _ x).symm
    _ ≡{n}≡ F.map Hom.id Hom.id x := F.map_contractive h h x
    _ = x := F.map_id x

theorem roll_unroll (t : towerObj F) :
    roll F (unroll F t) = t := by
  apply eq_of_dist
  intro n k
  cases k with
  | zero => exact dist_refl _ _
  | succ k =>
    calc F.map (embed F k) (proj F k) (unroll F t)
      _ ≡{n}≡ F.map (embed F k) (proj F k) (F.map (proj F n) (embed F n) (t.car (n + 1))) :=
        (F.map _ _).ne (conv n (unrollChain F t))
      _ = F.map (shift F k n) (shift F n k) (t.car (n + 1)) := (F.map_comp _ _ _ _ _).symm
      _ = shift F (n + 1) (k + 1) (t.car (n + 1)) := by rw [shift_succ_succ]
      _ ≡{n}≡ t.car (k + 1) := t.shift_car (Nat.lt_succ_self n)

end Indirection.Cofe

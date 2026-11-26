module

import Mathlib.Data.Nat.Basic
public import Indirection.ProgramLogic.RA.Auth
public import Indirection.ProgramLogic.RA.Nat

public section

namespace Indirection

/-! ## A contribution counter `Ctr`

For counting the contributions of client threads.
The key update is `auth n ⬝ frag a ~~> auth (n+1) ⬝ frag (a+1)`, bumping the local contribution and the shared bound together. -/

abbrev Ctr : Type := Auth ℕ

namespace Ctr

theorem valid_auth_frag {n a : ℕ}
    (h : RA.valid (Auth.auth n ⬝ Auth.frag a : Ctr)) :
    a ≤ n := by
  rw [Auth.auth_op_frag] at h
  obtain ⟨_, c, hc⟩ := h
  have hn : n = a + c := hc
  omega

theorem frag_op (a b : ℕ) :
    (Auth.frag a ⬝ Auth.frag b : Ctr) = Auth.frag (a + b) := by
  rfl

theorem update (n a : ℕ) :
    (Auth.auth n ⬝ Auth.frag a : Ctr) ~~> (· = Auth.auth (n + 1) ⬝ Auth.frag (a + 1)) := by
  apply Auth.update
  intro mz _ hd
  constructor
  · trivial
  · cases mz with
    | none =>
      have hn : n = a := hd
      show n + 1 = a + 1
      omega
    | some d =>
      have hn : n = a + d := hd
      show n + 1 = a + 1 + d
      omega

end Ctr

end Indirection

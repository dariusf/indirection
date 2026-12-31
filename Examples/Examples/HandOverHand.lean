import Indirection.ProgramLogic.HeapLang.Rules
import Indirection.ProgramLogic.HeapLang.Tactics
import Examples.More.HoareProto

set_option pp.fieldNotation false

open scoped Indirection.LangNotation SepNotation

namespace Indirection
open Generic

variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

-- CAS spin lock
def newLock : Val :=
  [v| fun _ -> ref 0]

def acquire : Val := [v|
  rec acquire l ->
    let b = CAS(l, 0, 1) in -- if value is 0, set it to 1
    ifz b then ()
    else acquire l]

def release : Val :=
  [v| fun l -> l := 0]

def lockInv (l : Loc) (R : HPred M) : HPred M :=
  (l ↦ᵥ .int 0 ∗ R) ∨ₕ l ↦ᵥ .int 1

def isLock (l : Loc) (R : HPred M) : HPred M :=
  ∃ₛ ι, inv ι (lockInv l R)

theorem isLock_dup {l : Loc} {R : HPred M} :
    isLock l R ⊢ (isLock l R ∗ isLock l R) := by
  unfold isLock
  apply HPred.ex_elim; intro x
  grw [← HPred.ex_intro x]
  apply ownInv_dup

theorem isLock_alloc {l : Loc} {R : HPred M} {E : Mask} :
    (l ↦ᵥ .int 0 ∗ R) ⊢ |={E}=> (isLock l R) := by
  unfold isLock lockInv
  grw [← ownInv_alloc, ← HPred.later_intro, ← HPred.or_intro_l]

theorem newLock_spec {R : HPred M} :
    ⊢ {{R}} [e| ~newLock ()] {{v. ∃ₛ l, ⌜v = .loc l⌝ ∗ isLock l R}} := by
  unfold newLock
  hoare_step
  hoare_step
  hoare_upd isLock_alloc
  -- hoare_step
  grw [← fupd_intro]
  xsimpl

theorem acquire_cas_spec {l : Loc} {R : HPred M} :
    ⊢ {{isLock l R}}
        [e| CAS(~l, 0, 1)]
      {{w. (⌜w = .int 0⌝ ∗ ▷ R) ∨ₕ ⌜w = .int 1⌝}} := by
  unfold isLock; hoare_norm with ι
  hoare_inv ι
  nth_rw 1 [lockInv]
  hoare_cases
  . hoare_step
    grw [← fupd_intro]
    nth_rw 2 [lockInv]
    grw [← HPred.or_intro_r, ← HPred.or_intro_l, ← HPred.later_intro]
    xsimpl
  . hoare_step
    grw [← fupd_intro]
    nth_rw 2 [lockInv]
    grw [← HPred.or_intro_r, ← HPred.or_intro_r]
    xsimpl

theorem acquire_spec {l : Loc} {R : HPred M} :
    ⊢ {{isLock l R}} [e| ~acquire ~l] {{_v. R}} := by
  hoare_loeb
  hoare_step
  grw [isLock_dup]
  hoare_step acquire_cas_spec
  hoare_cases
  . hoare_step
    hoare_step
    hoare_step
    grw [← fupd_intro]
    xsimpl
  . hoare_step
    hoare_step
    hoare_step
    grw [← fupd_intro]
    xsimpl

theorem release_spec {l : Loc} {R : HPred M} :
    ⊢ {{isLock l R ∗ R}} [e| ~release ~l] {{_v. emp}} := by
  hoare_step
  unfold isLock; hoare_norm with ι
  hoare_inv ι
  unfold lockInv
  grw [← HPred.or_intro_l]
  hoare_cases
  . hoare_step
    grw [← fupd_intro]
    xsimpl
  . hoare_step
    grw [← fupd_intro]
    xsimpl

structure Node where
  value : ℤ
  next : Loc
  lock : Loc

def Node.toVal (n : Node) : Val :=
  [v| (~n.value, (~n.next, ~n.lock))]

/-- Creates a list with a sentinel head (0) and a None next pointer -/
def newList : Val :=
  [v| fun _ ->
    let next = ref (inl ()) in
    let lock = ~newLock () in
    (0, (next, lock))]

/-- Assumes we hold n's lock.
Splices element x after node n -/
def link : Val :=
  [v| fun n x ->
    let rest = !(fst (snd n)) in
    let next = ref rest in
    let lock = ~newLock () in
    fst (snd n) := inr (x, (next, lock));
    ~release (snd (snd n))]

/-- Assumes we hold n's lock.
Inserts element x somewhere into the list rooted at n. -/
def insert : Val :=
  [v| rec insert n -> fun x ->
    let rest = !(fst (snd n)) in
    match rest with
    | inl _ -> ~link n x -- end of list
    | inr m ->
      let b = x ≤ fst m in
      ifz b then ~link n x else
        ~acquire (snd (snd m)); -- hand-over-hand
        ~release (snd (snd n));
        insert m x]

/-- Insert an element x into a sorted list rooted at head -/
def add : Val := [v|
  fun head x -> ~acquire (snd (snd head)); ~insert head x]

def nodeInvF (R : Node → HPred M) (n : Node) : HPred M :=
  n.next ↦ᵥ [v| inl ()] ∨ₕ
    (∃ₛ n2 : Node, n.next ↦ᵥ [v| inr ~n2.toVal] ∗ isLock n2.lock (R n2))

theorem nodeInvF_contractive : Contractive (nodeInvF (M := M)) := by
  unfold Contractive
  intro P Q k1 h x
  unfold nodeInvF
  apply agreeAt_or
  apply agreeAt_refl
  apply agreeAt_ex
  intro n2
  apply agreeAt_sep
  apply agreeAt_refl
  unfold isLock
  apply agreeAt_ex
  intro ι
  unfold lockInv ownInv
  apply agreeAt_sep
  · apply agreeAt_ownInvP
    intro k hk
    refine agreeAt_or ?_ agreeAt_refl k le_rfl
    apply agreeAt_sep agreeAt_refl
    exact agreeAt_of_agreeLt (h n2) hk
  · apply agreeAt_refl
  exact le_rfl

def nodeInv : Node → HPred M :=
  fixpoint nodeInvF nodeInvF_contractive

theorem nodeInv_unfold : nodeInv (M := M) = nodeInvF nodeInv :=
  fixpoint_unfold nodeInvF nodeInvF_contractive

theorem nodeInv_nil {n : Node} :
    n.next ↦ᵥ [v| inl ()] ⊢ nodeInv (M := M) n := by
  rw [nodeInv_unfold, nodeInvF]
  grw [← HPred.or_intro_l]

theorem nodeInv_cons {n n2 : Node} :
    n.next ↦ᵥ [v| inr ~n2.toVal] ∗ isLock n2.lock (nodeInv n2) ⊢ nodeInv (M := M) n := by
  nth_rw 2 [nodeInv_unfold]; unfold nodeInvF
  grw [← HPred.or_intro_r, ← HPred.ex_intro n2]

theorem newList_spec :
    ⊢ {{(emp : HPred M)}}
        [e| ~newList ()]
      {{v. ∃ₛ head : Node, ⌜v = head.toVal⌝ ∗
        isLock head.lock (nodeInv head)}} := by
  hoare_step
  hoare_step
  hoare_step with ln
  hoare_step
  hoare_step
  hoare_step with lk
  hoare_step
  hoare_step
  hoare_step
  grw [show (ln ↦ᵥ [v| inl ()] : HPred M) ⊢ nodeInv ⟨0, ln, lk⟩ from
    (by rw [nodeInv_unfold]; unfold nodeInvF; apply HPred.or_intro_l)]
  hoare_upd isLock_alloc
  hoare_step
  grw [← fupd_intro, ← HPred.ex_intro (⟨0, ln, lk⟩ : Node)]
  xsimpl
  rfl

/-- We hold the lock for n, represented by how we have nodeInv n.
We also need to have isLock for n.lock as we release it at the end. -/
theorem link_spec {n : Node} {x : ℤ} :
    ⊢ {{isLock n.lock (nodeInv n) ∗ nodeInv n}}
        [e| ~link ~n.toVal ~x]
      {{_v. (emp : HPred M)}} := by
  hoare_steps
  simp only [Node.toVal]
  hoare_steps
  nth_grw 2 [nodeInv_unfold]; unfold nodeInvF; hoare_cases
  next =>
    -- nothing case
    -- repeat
    iterate 16 hoare_step
    -- TODO need a better way to take steps and not unfold release
    rename_i ln ll
    -- we have taken the lock of n and can modify it.
    -- we modify its next ptr to a new node n2 with an unheld lock and no next ptr.
    -- now we have to reestablish nodeInv for n. we do this using the right disjunct.

    -- #print nodeInvF

    let n2 : Node := ⟨x, ln, ll⟩

    -- we have to show first that the tail of the next node satisfies nodeInv. this is easy as it's the empty list.
    hoare_upd (nodeInv_nil (n := n2))

    -- then allocate a lock inv to establish isLock ll, using the new nodeInv as lock invariant.

    hoare_upd (isLock_alloc (l := ll) (R := nodeInv n2))

    -- then package it up
    hoare_upd (nodeInv_cons (n2 := n2))

    hoare_step release_spec
    apply fupd_intro

  next =>
    -- the next node is node n1
    rename_i n1
    iterate 16 hoare_step
    rename_i ln ll

    -- we created the new node n2, which points to the previously-next node n1
    let n2 : Node := ⟨x, ln, ll⟩

    -- we have to establish nodeInv n to release the lock.
    -- #print nodeInvF
    -- ∃ₛ n2, Node.next n ↦ᵥ [v| inr ~(Node.toVal n2)] ∗ isLock (Node.lock n2) (nodeInv n2)

    -- this requires nodeInv n2, then allocate a lock to contain it.
    -- to derive that, we need to first derive isLock n1.lock (nodeInv n1), which we have already.
    hoare_upd (nodeInv_cons (n := n2))

    -- the rest of the proof is the same as before
    hoare_upd (isLock_alloc (l := ll) (R := nodeInv n2))
    hoare_upd (nodeInv_cons (n2 := n2))
    hoare_step release_spec
    apply fupd_intro

/-- insert releases, relinquishing ownership of nodeInv n -/
theorem insert_spec {n : Node} {x : ℤ} :
    ⊢ {{isLock n.lock (nodeInv n) ∗ nodeInv n}}
        [e| ~insert ~n.toVal ~x]
      {{_v. emp}} := by
  hoare_loeb generalizing n
  hoare_steps
  simp only [Node.toVal]
  hoare_steps
  nth_grw 4 [nodeInv_unfold]; unfold nodeInvF; hoare_cases
  next =>
    hoare_step
    hoare_step
    hoare_step
    hoare_upd nodeInv_nil
    hoare_step link_spec
    hoare_step
    xsimpl
  next =>
    rename_i n1
    hoare_steps
    simp only [Node.toVal]
    hoare_steps
    split
    . hoare_step
      hoare_upd nodeInv_cons
      hoare_step link_spec
      hoare_step
      xsimpl
    . hoare_steps
      grw [isLock_dup (l := n1.lock)]
      hoare_step acquire_spec
      hoare_step
      hoare_step
      hoare_step
      grw [isLock_dup (l := n1.lock)]
      hoare_upd nodeInv_cons
      hoare_step (release_spec (R := nodeInv n))
      hoare_step
      hoare_step
      hoare_step
      xsimpl

theorem add_spec {head : Node} {x : ℤ} :
    ⊢ {{isLock head.lock (nodeInv head)}}
      [e| ~add ~head.toVal ~x]
      {{_v. emp}} := by
  hoare_steps
  simp only [Node.toVal]
  hoare_steps
  grw [isLock_dup]
  hoare_step acquire_spec
  hoare_step
  hoare_step insert_spec
  hoare_step
  rfl

def client : Expr :=
  [e| let head = ~newList () in fork (~add head 1); ~add head 2]

/-- Just safety -/
theorem client_spec :
    ⊢ {{(emp : HPred M)}} client {{_v. Trueₕ}} := by
  unfold client
  hoare_step newList_spec with l
  hoare_step
  grw [isLock_dup]
  apply hoare_fork_bind
  . hoare_step add_spec
    hoare_step
    rfl
  . hoare_step add_spec
    hoare_step
    rfl

end Indirection

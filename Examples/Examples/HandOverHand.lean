import Indirection.ProgramLogic.HeapLang.Rules
import Indirection.ProgramLogic.HeapLang.Tactics

set_option pp.fieldNotation false

open scoped Classical
open scoped Indirection.LangNotation SepNotation

namespace Indirection
open Generic

variable {M : Type → Type} [∀ P, RA (M P)] [StdRA M]

-- CAS spin lock
def newLock : Val :=
  [v| fun _ -> ref 0]

-- if value is 0, set it to 1
def acquire : Val := [v|
  rec acquire l ->
    let b = CAS(l, 0, 1) in
    ifz b then ()
    else acquire l ]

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
  hoare_frame_fupd hoare_ref
  -- allocate invariant and prove final entailment
  intro l
  xsimpl
  grw [isLock_alloc]; apply fupd_mono
  xsimpl

theorem acquire_cas_spec {l : Loc} {R : HPred M} :
    ⊢ {{isLock l R}} [e| CAS(~l, 0, 1)] {{w. (⌜w = .int 0⌝ ∗ ▷ R) ∨ₕ ⌜w = .int 1⌝}} := by
  unfold isLock
  apply hoare_ex; intro ι
  grw [← hoare_inv_open (Mask.mem_top _)]
  rw [lockInv, HPred.later_or]
  apply hoare_or
  · rw [later_sepConj]
    grw [← hoare_pre_later_l]
    hoare_frame hoare_cas; intro w
    rw [casRes_succ, casNew_succ]
    grw [← HPred.or_intro_r, ← HPred.or_intro_l, ← HPred.later_intro (P := l ↦ᵥ _)]
    xsimpl
  · grw [← hoare_pre_later]
    hoare_frame hoare_cas; intro w
    rw [casRes_fail (by simp), casNew_fail (by simp)]
    grw [← HPred.or_intro_r, ← HPred.or_intro_r, ← HPred.later_intro]
    xsimpl

theorem acquire_spec {l : Loc} {R : HPred M} :
    ⊢ {{isLock l R}} [e| ~acquire ~l] {{_v. R}} := by
  unfold acquire
  apply hoare_fix (Pf := fun _ : Unit => isLock l R) (arg := fun _ => .loc l) (Φ := fun _ _ => R) (x := ())
  intro _
  norm_subst
  -- hoare_frame acquire_cas_spec
  nth_grw 2 [isLock_dup]
  apply hoare_bind
  · hoare_frame acquire_cas_spec
    intro v; rfl
  intro w; norm_subst




  -- hoare_step


  -- simp
  -- hoare_step

  -- hoare_step
  sorry

theorem release_spec {l : Loc} {R : HPred M} :
    ⊢ {{isLock l R ∗ R}} [e| ~release ~l] {{_v. emp}} := by
  sorry

structure Node where
  value : ℤ
  next : Loc
  lock : Loc

def Node.toVal (n : Node) : Val :=
  [v| (~n.value, (~n.next, ~n.lock))]

def newList : Val :=
  [v| fun _ ->
    let next = ref (inl ()) in
    let lock = ~newLock () in
    (0, (next, lock))]

def link : Val :=
  [v| fun n x rest ->
    let next = ref rest in
    let lock = ~newLock () in
    fst (snd n) := inr (x, (next, lock));
    ~release (snd (snd n))]

def insert : Val :=
  [v| rec insert n -> fun x ->
    let rest = !(fst (snd n)) in
    match rest with
    | inl _ -> ~link n x rest
    | inr m ->
      let b = x ≤ fst m in
      ifz b then ~link n x rest else
        ~acquire (snd (snd m));
        ~release (snd (snd n));
        insert m x]

def add : Val :=
  [v| fun head x -> ~acquire (snd (snd head)); ~insert head x]

def nodeInvF (R : Node → HPred M) (n : Node) : HPred M :=
  n.next ↦ᵥ [v| inl ()] ∨ₕ
    (∃ₛ n2 : Node, n.next ↦ᵥ [v| inr ~n2.toVal] ∗ isLock n2.lock (R n2))

theorem nodeInvF_contractive : Contractive (nodeInvF (M := M)) := by
  sorry

def nodeInv : Node → HPred M :=
  fixpoint nodeInvF nodeInvF_contractive

theorem nodeInv_unfold : nodeInv (M := M) = nodeInvF nodeInv := by
  sorry

theorem newList_spec :
    ⊢ {{(emp : HPred M)}} [e| ~newList ()]
      {{v. ∃ₛ head : Node, ⌜v = head.toVal⌝ ∗ isLock head.lock (nodeInv head)}} := by
  sorry

theorem link_spec {n : Node} {x : ℤ} {rest : Val} :
    ⊢ {{isLock n.lock (nodeInv n) ∗ n.next ↦ᵥ rest ∗
        (⌜rest = [v| inl ()]⌝ ∨ₕ
          (∃ₛ n2 : Node, ⌜rest = [v| inr ~n2.toVal]⌝ ∗ isLock n2.lock (nodeInv n2)))}}
      [e| ~link ~n.toVal ~x ~rest]
      {{_v. (emp : HPred M)}} := by
  sorry

theorem insert_spec {n : Node} {x : ℤ} :
    ⊢ {{isLock n.lock (nodeInv n) ∗ nodeInv n}}
      [e| ~insert ~n.toVal ~x]
      {{_v. (emp : HPred M)}} := by
  sorry

theorem add_spec {head : Node} {x : ℤ} :
    ⊢ {{isLock head.lock (nodeInv head)}}
      [e| ~add ~head.toVal ~x]
      {{_v. (emp : HPred M)}} := by
  sorry

def client : Expr :=
  [e| let head = ~newList () in fork (~add head 1); ~add head 2]

theorem client_spec :
    ⊢ {{(emp : HPred M)}} client {{_v. Trueₕ}} := by
  sorry

end Indirection

import Indirection.ProgramLogic.HeapLang.Lang

namespace Indirection

open Language

/-! # Plumbing for hoare_pures -/

instance instRedexAdd (m n : ℤ) :
    PureCtx (Expr := Expr) (.add (.val (.int m)) (.val (.int n))) (.val (.int (m + n))) where
  step σ := Step.head (Head.add m n σ)
  det σ e2 σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

instance instRedexMul (m n : ℤ) :
    PureCtx (Expr := Expr) (.mul (.val (.int m)) (.val (.int n))) (.val (.int (m * n))) where
  step σ := Step.head (Head.mul m n σ)
  det σ e2 σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

instance instRedexLe (m n : ℤ) :
    PureCtx (Expr := Expr) (.le (.val (.int m)) (.val (.int n))) (.val (.int (if m ≤ n then 0 else 1))) where
  step σ := Step.head (Head.le m n σ)
  det σ e2 σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

instance instRedexEq (m n : ℤ) :
    PureCtx (Expr := Expr) (.eq (.val (.int m)) (.val (.int n))) (.val (.int (if m = n then 0 else 1))) where
  step σ := Step.head (Head.eq m n σ)
  det σ e2 σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

instance instLetv (x : Binder) (v : Val) (e : Expr) :
    PureCtx (Expr := Expr) (.letin x (.val v) e) (Expr.subst' x v e) where
  step σ := Step.head (Head.letv x v e σ)
  det σ e2 σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

instance instRecf (f x : Binder) (e : Expr) :
    PureCtx (Expr := Expr) (.recf f x e) (.val (.recv f x e)) where
  step σ := Step.head (Head.recf f x e σ)
  det σ e2 σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

theorem beta_redex (f x : Binder) (body : Expr) (v : Val) :
    PureCtx (Expr := Expr) (.app (.val (.recv f x body)) (.val v)) (recUnfold f x body v) where
  step σ := Step.head (Head.beta f x body v σ)
  det σ e2 σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

instance instBeta (x : Binder) (body : Expr) (v : Val) :
    PureCtx (Expr := Expr) (.app (.val (.recv .anon x body)) (.val v)) (Expr.subst' x v body) :=
  beta_redex .anon x body v

instance instIfzZero (e1 e2 : Expr) :
    PureCtx (Expr := Expr) (.ifz (.val (.int 0)) e1 e2) e1 where
  step σ := Step.head (Head.ifz_zero e1 e2 σ)
  det σ e2' σ' fs h := by
    cases Step.val_head h with
    | ifz_zero => exact ⟨rfl, rfl, rfl⟩
    | ifz_nz _ _ _ _ hn => exact absurd rfl hn

theorem ifz_nz_redex {m : ℤ} (hm : m ≠ 0) (e1 e2 : Expr) :
    PureCtx (Expr := Expr) (.ifz (.val (.int m)) e1 e2) e2 where
  step σ := Step.head (Head.ifz_nz m e1 e2 σ hm)
  det σ e2' σ' fs h := by
    cases Step.val_head h with
    | ifz_zero => exact absurd rfl hm
    | ifz_nz => exact ⟨rfl, rfl, rfl⟩

instance instPair (v1 v2 : Val) :
    PureCtx (Expr := Expr) (.pair (.val v1) (.val v2)) (.val (.pairv v1 v2)) where
  step σ := Step.head (Head.pairv v1 v2 σ)
  det σ e2 σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

instance instFst (v1 v2 : Val) :
    PureCtx (Expr := Expr) (.fst (.val (.pairv v1 v2))) (.val v1) where
  step σ := Step.head (Head.fst v1 v2 σ)
  det σ e2 σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

instance instSnd (v1 v2 : Val) :
    PureCtx (Expr := Expr) (.snd (.val (.pairv v1 v2))) (.val v2) where
  step σ := Step.head (Head.snd v1 v2 σ)
  det σ e2 σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

instance instInj1 (v : Val) : PureCtx (Expr := Expr) (.inj1 (.val v)) (.val (.inj1 v)) where
  step σ := Step.head (Head.inj1 v σ)
  det σ e2 σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

instance instInj2 (v : Val) : PureCtx (Expr := Expr) (.inj2 (.val v)) (.val (.inj2 v)) where
  step σ := Step.head (Head.inj2 v σ)
  det σ e2 σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

instance instCase1 (v : Val) (x1 x2 : Binder) (e1 e2 : Expr) :
    PureCtx (Expr := Expr) (.case (.val (.inj1 v)) x1 e1 x2 e2) (Expr.subst' x1 v e1) where
  step σ := Step.head (Head.case1 v x1 x2 e1 e2 σ)
  det σ e' σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

instance instCase2 (v : Val) (x1 x2 : Binder) (e1 e2 : Expr) :
    PureCtx (Expr := Expr) (.case (.val (.inj2 v)) x1 e1 x2 e2) (Expr.subst' x2 v e2) where
  step σ := Step.head (Head.case2 v x1 x2 e1 e2 σ)
  det σ e' σ' fs h := by cases Step.val_head h; exact ⟨rfl, rfl, rfl⟩

/-! ### Congruence instances -/

instance instCtxAppL (e e' e2 : Expr) [PureCtx e e'] : PureCtx (Expr := Expr) (.app e e2) (.app e' e2) :=
  PureCtx.frame (Frame.appL e2)
instance instCtxAppR (v1 : Val) (e e' : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.app (.val v1) e) (.app (.val v1) e') := PureCtx.frame (Frame.appR v1)
instance instCtxLet (x : Binder) (e e' e2 : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.letin x e e2) (.letin x e' e2) := PureCtx.frame (Frame.letK x e2)
instance instCtxIfz (e e' e1 e2 : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.ifz e e1 e2) (.ifz e' e1 e2) := PureCtx.frame (Frame.ifzK e1 e2)
instance instCtxAddL (e e' e2 : Expr) [PureCtx e e'] : PureCtx (Expr := Expr) (.add e e2) (.add e' e2) :=
  PureCtx.frame (Frame.addL e2)
instance instCtxAddR (v1 : Val) (e e' : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.add (.val v1) e) (.add (.val v1) e') := PureCtx.frame (Frame.addR v1)
instance instCtxMulL (e e' e2 : Expr) [PureCtx e e'] : PureCtx (Expr := Expr) (.mul e e2) (.mul e' e2) :=
  PureCtx.frame (Frame.mulL e2)

instance instCtxMulR (v1 : Val) (e e' : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.mul (.val v1) e) (.mul (.val v1) e') := PureCtx.frame (Frame.mulR v1)
instance instCtxLeL (e e' e2 : Expr) [PureCtx e e'] : PureCtx (Expr := Expr) (.le e e2) (.le e' e2) :=
  PureCtx.frame (Frame.leL e2)

instance instCtxLeR (v1 : Val) (e e' : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.le (.val v1) e) (.le (.val v1) e') := PureCtx.frame (Frame.leR v1)

instance instCtxEqL (e e' e2 : Expr) [PureCtx e e'] : PureCtx (Expr := Expr) (.eq e e2) (.eq e' e2) :=
  PureCtx.frame (Frame.eqL e2)

instance instCtxEqR (v1 : Val) (e e' : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.eq (.val v1) e) (.eq (.val v1) e') := PureCtx.frame (Frame.eqR v1)
instance instCtxRef (e e' : Expr) [PureCtx e e'] : PureCtx (Expr := Expr) (.ref e) (.ref e') :=
  PureCtx.frame Frame.refK
instance instCtxLoad (e e' : Expr) [PureCtx e e'] : PureCtx (Expr := Expr) (.load e) (.load e') :=
  PureCtx.frame Frame.loadK
instance instCtxStoreL (e e' e2 : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.store e e2) (.store e' e2) := PureCtx.frame (Frame.storeL e2)
instance instCtxStoreR (v1 : Val) (e e' : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.store (.val v1) e) (.store (.val v1) e') := PureCtx.frame (Frame.storeR v1)
instance instCtxFaaL (e e' e2 : Expr) [PureCtx e e'] : PureCtx (Expr := Expr) (.faa e e2) (.faa e' e2) :=
  PureCtx.frame (Frame.faaL e2)
instance instCtxFaaR (v1 : Val) (e e' : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.faa (.val v1) e) (.faa (.val v1) e') := PureCtx.frame (Frame.faaR v1)
instance instCtxCasL (e e' e2 e3 : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.cas e e2 e3) (.cas e' e2 e3) := PureCtx.frame (Frame.casL e2 e3)
instance instCtxCasM (v1 : Val) (e e' e3 : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.cas (.val v1) e e3) (.cas (.val v1) e' e3) := PureCtx.frame (Frame.casM v1 e3)
instance instCtxCasR (v1 v2 : Val) (e e' : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.cas (.val v1) (.val v2) e) (.cas (.val v1) (.val v2) e') :=
  PureCtx.frame (Frame.casR v1 v2)
instance instCtxPairL (e e' e2 : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.pair e e2) (.pair e' e2) := PureCtx.frame (Frame.pairL e2)
instance instCtxPairR (v1 : Val) (e e' : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.pair (.val v1) e) (.pair (.val v1) e') := PureCtx.frame (Frame.pairR v1)
instance instCtxFst (e e' : Expr) [PureCtx e e'] : PureCtx (Expr := Expr) (.fst e) (.fst e') :=
  PureCtx.frame Frame.fstK
instance instCtxSnd (e e' : Expr) [PureCtx e e'] : PureCtx (Expr := Expr) (.snd e) (.snd e') :=
  PureCtx.frame Frame.sndK
instance instCtxInj1 (e e' : Expr) [PureCtx e e'] : PureCtx (Expr := Expr) (.inj1 e) (.inj1 e') :=
  PureCtx.frame Frame.inj1K
instance instCtxInj2 (e e' : Expr) [PureCtx e e'] : PureCtx (Expr := Expr) (.inj2 e) (.inj2 e') :=
  PureCtx.frame Frame.inj2K
instance instCtxCase (x1 x2 : Binder) (e e' e1 e2 : Expr) [PureCtx e e'] :
    PureCtx (Expr := Expr) (.case e x1 e1 x2 e2) (.case e' x1 e1 x2 e2) :=
  PureCtx.frame (Frame.caseK x1 e1 x2 e2)

end Indirection

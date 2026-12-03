namespace Indirection

inductive Binder where
  | anon
  | named (x : String)
  deriving DecidableEq

instance : Coe String Binder := ⟨.named⟩

end Indirection

module

public import QuantumAlgorithmResearch.MultivarNorm.JointMemoryData
/-! # Active memory amplification with a separate original identity label -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

def packingAmplifyTag {B M : Type} : ((B × M) ⊕ Unit) → Unit ⊕ M
  | Sum.inl (_,m) => Sum.inr m
  | Sum.inr _ => Sum.inl ()
def packingAmplifyPort {B M : Type} : ((B × M) ⊕ Unit) → B ⊕ Unit
  | Sum.inl (b,_) => Sum.inl b
  | Sum.inr u => Sum.inr u
noncomputable def packingAmplifyFrame {Aux B M : Type} [DecidableEq M]
    (R : Matrix Aux (B ⊕ Unit) ℂ) : Matrix ((Unit ⊕ M) × Aux) ((B × M) ⊕ Unit) ℂ :=
  packingMemoryFrame R packingAmplifyTag packingAmplifyPort

end QuantumAlgorithmResearch.MultivarNorm

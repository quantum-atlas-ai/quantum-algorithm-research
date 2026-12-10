module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticData
/-! # A sharp noncommuting test tuple in the original specified-block domain -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- This tuple saturates the xy bound, unlike the smaller earlier smoke-test tuple. -/
noncomputable def quadraticSharpTuple : Bool → Matrix (Fin 2) (Fin 2) ℂ
  | false => !![0,1; 0,0]
  | true => !![0,0; 1/2,0]

end QuantumAlgorithmResearch.MultivarNorm

import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaReferenceElimination
set_option backward.isDefEq.respectTransparency false
/-! The original signed suffix is eliminated by the same generated reference.
The last negative coefficient is retained only at the rightmost pivot. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaReferenceEliminationRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open BoundaryMajoranaTailData BoundaryMajoranaTailError BoundaryMajoranaReferenceElimination
open scoped Classical Matrix.Norms.L2Operator

example (v : Array ℚ) (j : Fin (v.size-1)) :
    (referencePlane v j.val)ᴴ*ᵥ
      (fun q : Bool => if q then (beta v j.val:ℂ) else (coefficient v j.val:ℂ))=
      (fun q : Bool => if q then 0 else (Real.sqrt (tailMass v j.val:ℝ):ℂ)) :=
  referencePlane_eliminates_pair v j

example (v : Array ℚ) (j : ℕ) :
    tailMass v j=(coefficient v j)^2+tailMass v (j+1) := tailMass_succ v j

example (v : Array ℚ) (j : Fin (v.size-1)) (ht : tailMass v j.val=0) :
    beta v j.val=0 := beta_zero_tail v j ht

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaReferenceEliminationRegression

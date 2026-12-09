import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailError
set_option backward.isDefEq.respectTransparency false
/-! Every emitted descriptor is produced from the original exact array.
The full-square accuracy uses the same actual probability and signs. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaTailDataRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open BoundaryMajoranaTailData TaylorTreeRotation TaylorControlledNode BoundaryMajoranaGivensData
open scoped Classical Matrix.Norms.L2Operator

example (v : Array ℚ) (b : ℕ) (p : Step v.size) (hp : p ∈ produce v b) :
    0<p.D ∧ p.A ≤ p.D ∧ p.data.1^2+p.data.2^2=1 ∧
      (p.A:ℚ)/(p.D:ℚ)=(coefficient v p.pivot.val)^2/tailMass v p.pivot.val :=
  ⟨(produce_domain v b p hp).1,(produce_domain v b p hp).2,
    produce_circle v b p hp,produce_ratio v b p hp⟩

example (v : Array ℚ) (j : Fin v.size) (b : ℕ) (ht : tailMass v j.val≠0) :
    ‖realRotation (halfData v j.val b)*realRotation (halfData v j.val b)-
      planeRotation
        (signReal (negativeCos v j.val)*Real.sqrt ((coefficient v j.val:ℝ)^2/(tailMass v j.val:ℝ)))
        (signReal (negativeSin v j.val)*Real.sqrt (1-(coefficient v j.val:ℝ)^2/(tailMass v j.val:ℝ)))‖ ≤
          4/(2:ℝ)^b := by
  simpa only [BoundaryMajoranaTailError.referencePlane,ite_eq_right ht] using
    BoundaryMajoranaTailError.actual_square_error v j b

example (v : Array ℚ) (j b : ℕ) (ht : tailMass v j=0) : halfData v j b=(1,0) :=
  halfData_zero_tail v j b ht

example (v : Array ℚ) (b : ℕ) (hv : v.size ≤ 1) : produce v b=[] :=
  produce_small v b hv

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaTailDataRegression

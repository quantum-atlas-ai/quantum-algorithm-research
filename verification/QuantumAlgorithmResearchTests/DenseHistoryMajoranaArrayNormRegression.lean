import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaArrayNorm
set_option backward.isDefEq.respectTransparency false
/-! The finite integer-root envelope bounds the same actual full-spin matrix.
Exact positive squares still retain the one-step upper margin. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaArrayNormRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open BoundaryMajoranaLinear BoundaryMajoranaArrayNorm
open scoped Classical Matrix.Norms.L2Operator

example {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) :
    0 ≤ (BoundaryMajoranaNormData.produce x.v b).upper ∧
      ‖observable (arrayCoefficients x)‖ ≤ ((BoundaryMajoranaNormData.produce x.v b).upper:ℝ) ∧
        ((BoundaryMajoranaNormData.produce x.v b).upper:ℝ)-‖observable (arrayCoefficients x)‖ ≤
          1/(2:ℝ)^b := produced_norm_envelope x b

example (b : ℕ) : BoundaryMajoranaNormData.normUpper #[] b=0 := by
  apply BoundaryMajoranaNormData.normUpper_zero
  rw [BoundaryMajoranaNormData.mass_eq_sum]
  exact Finset.sum_eq_zero (fun i _ => Fin.elim0 i)

example (v : Array ℚ) (b : ℕ) (hm : 0<BoundaryMajoranaNormData.mass v) :
    Real.sqrt (BoundaryMajoranaNormData.mass v:ℝ)<(BoundaryMajoranaNormData.normUpper v b:ℝ) :=
  BoundaryMajoranaNormData.norm_lt_normUpper v b hm

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaArrayNormRegression

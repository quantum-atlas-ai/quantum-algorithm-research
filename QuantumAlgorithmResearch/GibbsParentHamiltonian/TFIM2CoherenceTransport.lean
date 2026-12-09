module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherenceLinearAlgebra

@[expose] public section

/-! # Exact transpose decomposition of a four-coordinate coherence matrix

This is a literal complex matrix identity for six arbitrary entries. The
actual-entry module supplies those entries from the physical complete Gram.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- Normalized transpose-even and transpose-odd coordinates split the
six-entry four-dimensional matrix into two complete two-dimensional blocks. -/
theorem tfim2CohTransposeBasis_conj_six (d0 f0 g z d1 f1 : ℂ) :
    tfim2CohTransposeBasisᴴ *
      (!![d0, f0, g, z; f0, d0, z, g;
        g, z, d1, f1; z, g, f1, d1] : Matrix (Fin 4) (Fin 4) ℂ) *
        tfim2CohTransposeBasis =
      tfim2CohJoin !![d0 + f0, g + z; g + z, d1 + f1]
        !![d0 - f0, g - z; g - z, d1 - f1] := by
  have hs := tfim2CohTransposeScale_sq
  have hstar : (starRingEnd ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  unfold tfim2CohTransposeBasis
  generalize hcoef : ((1 / Real.sqrt 2 : ℝ) : ℂ) = c at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2CohJoin, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, hstar]
  all_goals ring_nf
  all_goals norm_num [hs]
  all_goals ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian

import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherencePositivity

/-! Strict consumers of the two actual four-dimensional coherence sectors.

The parent matrices and original full-space coordinate lists are restated
literally. The final consumers quantify over complex vectors. No entry
identity, target positivity, or frequency-injectivity premise is supplied.
-/

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsTFIM2CoherenceRegression

/-- A real symmetric determinant criterion acts on complex coordinates. -/
example (a b d : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (!![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).PosDef :=
  fullRealSymmTwo_posDef a b d ha hdet

/-- All three ordered-gap estimates use the actual shared half-gap relation. -/
example (x y : ℝ) (hy : 0 < y) (hxy : y < x) :
    let a := (x - y) / 2
    let b := (x + y) / 2
    let qa := Real.exp (-(a ^ 2))
    let qb := Real.exp (-(b ^ 2))
    let Q := qa * qb * Real.cosh (y / 2) ^ 2
    Q ≤ (qa * Real.cosh a) * (qa * Real.exp a) ∧
      Q ≤ (qa * Real.cosh a) * (qb * Real.cosh b) ∧
      Q < (qa * Real.exp (-a)) * (qb * Real.exp b) := by
  simpa only [tfim2CohQ, tfim2CohA, tfim2CohB, tfim2CohQa, tfim2CohQb,
    tfim2CohHalfA, tfim2CohHalfB] using
    And.intro (tfim2Coh_Q_le_A_qa_exp x y hy hxy)
      (And.intro (tfim2Coh_Q_le_AB x y) (tfim2Coh_Q_lt_edges x y hy))

/-- The transpose basis is a complete normalized four-column basis. -/
example :
    let U : Matrix (Fin 4) (Fin 4) ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      !![1, 0, 1, 0; 1, 0, -1, 0; 0, 1, 0, 1; 0, 1, 0, -1]
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 :=
  ⟨tfim2CohTransposeBasis_conjTranspose_mul, tfim2CohTransposeBasis_mul_conjTranspose⟩

/-- Both original four-coordinate submatrices of the actual complete
comparison matrix are positive definite, with only physical parameter hypotheses. -/
example (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) :
    (((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β).submatrix
      (![ (0, 1), (1, 0), (1, 3), (3, 1)] : Fin 4 → Fin 4 × Fin 4)
      (![ (0, 1), (1, 0), (1, 3), (3, 1)] : Fin 4 → Fin 4 × Fin 4)).PosDef ∧
    (((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β).submatrix
      (![ (0, 2), (2, 0), (2, 3), (3, 2)] : Fin 4 → Fin 4 × Fin 4)
      (![ (0, 2), (2, 0), (2, 3), (3, 2)] : Fin 4 → Fin 4 × Fin 4)).PosDef :=
  ⟨tfim2CohMinusBlock_posDef J h β hJ hh hβ,
    tfim2CohPlusBlock_posDef J h β hJ hh hβ⟩

/-- This quantifies over both transpose signs and both physical sectors,
so all four actual two-dimensional blocks are consumed. -/
example (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β) (sigma : Fin 2) :
    let U : Matrix (Fin 4) (Fin 4) ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      !![1, 0, 1, 0; 1, 0, -1, 0; 0, 1, 0, 1; 0, 1, 0, -1]
    let e : Fin 2 → Fin 4 := (![![0, 1], ![2, 3]] : Fin 2 → Fin 2 → Fin 4) sigma
    let Mminus := ((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β).submatrix
      (![ (0, 1), (1, 0), (1, 3), (3, 1)] : Fin 4 → Fin 4 × Fin 4)
      (![ (0, 1), (1, 0), (1, 3), (3, 1)] : Fin 4 → Fin 4 × Fin 4)
    let Mplus := ((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β).submatrix
      (![ (0, 2), (2, 0), (2, 3), (3, 2)] : Fin 4 → Fin 4 × Fin 4)
      (![ (0, 2), (2, 0), (2, 3), (3, 2)] : Fin 4 → Fin 4 × Fin 4)
    ((Uᴴ * Mminus * U).submatrix e e).PosDef ∧
      ((Uᴴ * Mplus * U).submatrix e e).PosDef :=
  ⟨tfim2CohMinusPair_posDef J h β hJ hh hβ sigma,
    tfim2CohPlusPair_posDef J h β hJ hh hβ sigma⟩

/-- Every nonzero complex vector in either original four-dimensional
sector has strictly positive actual comparison form. -/
example (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) (hβ : 0 < β)
    (z : Fin 4 → ℂ) (hz : z ≠ 0) :
    (0 : ℂ) < (∑ i : Fin 4, ∑ j : Fin 4, star (z i) *
      (((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β)
        ((![ (0, 1), (1, 0), (1, 3), (3, 1)] : Fin 4 → Fin 4 × Fin 4) i)
        ((![ (0, 1), (1, 0), (1, 3), (3, 1)] : Fin 4 → Fin 4 × Fin 4) j)) * z j) ∧
    (0 : ℂ) < (∑ i : Fin 4, ∑ j : Fin 4, star (z i) *
      (((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β)
        ((![ (0, 2), (2, 0), (2, 3), (3, 2)] : Fin 4 → Fin 4 × Fin 4) i)
        ((![ (0, 2), (2, 0), (2, 3), (3, 2)] : Fin 4 → Fin 4 × Fin 4) j)) * z j) := by
  constructor
  · simpa only [dotProduct, Matrix.mulVec, tfim2CohMinusBlock, Matrix.submatrix_apply,
      tfim2CohMinusCoord, tfim2FullDifferenceMatrix, Pi.star_apply, Finset.mul_sum,
      mul_assoc] using (tfim2CohMinusBlock_posDef J h β hJ hh hβ).dotProduct_mulVec_pos hz
  · simpa only [dotProduct, Matrix.mulVec, tfim2CohPlusBlock, Matrix.submatrix_apply,
      tfim2CohPlusCoord, tfim2FullDifferenceMatrix, Pi.star_apply, Finset.mul_sum,
      mul_assoc] using (tfim2CohPlusBlock_posDef J h β hJ hh hβ).dotProduct_mulVec_pos hz

end GibbsTFIM2CoherenceRegression

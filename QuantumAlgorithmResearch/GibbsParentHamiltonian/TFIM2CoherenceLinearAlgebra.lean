module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherenceModel

@[expose] public section

/-! # Complex two-dimensional criteria and complete transpose transport

The determinant criterion is proved over the complex coordinate space by
an explicit triangular congruence with a positive diagonal matrix. The
four-dimensional direct sum and normalized transpose basis then preserve
positive definiteness on every complex coordinate vector.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- The strict real determinant criterion gives complex positive definiteness. -/
theorem fullRealSymmTwo_posDef (a b d : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (fullRealSymmTwo a b d).PosDef := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![1, ((b / a : ℝ) : ℂ); 0, 1]
  let D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![(a : ℂ), (((a * d - b ^ 2) / a : ℝ) : ℂ)]
  have hD : D.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · exact Complex.zero_lt_real.mpr ha
    · exact Complex.zero_lt_real.mpr (div_pos hdet ha)
  have hL : Function.Injective L.mulVec := by
    intro v w hvw
    have h0 := congrFun hvw 0
    have h1 := congrFun hvw 1
    simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    funext i
    fin_cases i
    · rw [h1] at h0
      exact add_right_cancel h0
    · exact h1
  have heq : Lᴴ * D * L = fullRealSymmTwo a b d := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, D, fullRealSymmTwo, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two]
    all_goals field_simp [haC]
    all_goals ring
  rw [← heq]
  exact hD.conjTranspose_mul_mul_same hL

/-- The direct sum of two complex positive-definite blocks is positive definite. -/
theorem tfim2CohJoin_posDef {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (tfim2CohJoin A B).PosDef := by
  have hH : (tfim2CohJoin A B).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tfim2CohJoin, Matrix.conjTranspose_apply,
        hA.isHermitian.apply, hB.isHermitian.apply]
  have hq (z : Fin 4 → ℂ) :
      star z ⬝ᵥ (tfim2CohJoin A B *ᵥ z) =
        star (![z 0, z 1] : Fin 2 → ℂ) ⬝ᵥ (A *ᵥ ![z 0, z 1]) +
        star (![z 2, z 3] : Fin 2 → ℂ) ⬝ᵥ (B *ᵥ ![z 2, z 3]) := by
    simp [tfim2CohJoin, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two]
    ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH ?_
  intro z hz
  have hsplit : (![z 0, z 1] : Fin 2 → ℂ) ≠ 0 ∨
      (![z 2, z 3] : Fin 2 → ℂ) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hz
    funext i
    fin_cases i
    · simpa using congrFun hn.1 0
    · simpa using congrFun hn.1 1
    · simpa using congrFun hn.2 0
    · simpa using congrFun hn.2 1
  rw [hq]
  rcases hsplit with hleft | hright
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hleft)
      (hB.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hB.dotProduct_mulVec_pos hright)

/-- Exact normalization used by all four transpose columns. -/
theorem tfim2CohTransposeScale_sq :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
  have hr : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using congrArg Complex.ofReal hr

/-- All four normalized transpose columns are orthonormal. -/
theorem tfim2CohTransposeBasis_conjTranspose_mul :
    tfim2CohTransposeBasisᴴ * tfim2CohTransposeBasis = 1 := by
  have hs := tfim2CohTransposeScale_sq
  have hstar : (starRingEnd ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  unfold tfim2CohTransposeBasis
  generalize hcoef : ((1 / Real.sqrt 2 : ℝ) : ℂ) = c at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, hstar]
  all_goals ring_nf
  all_goals norm_num [hs]

/-- The normalized transpose change of basis covers the complete four-dimensional sector. -/
theorem tfim2CohTransposeBasis_mul_conjTranspose :
    tfim2CohTransposeBasis * tfim2CohTransposeBasisᴴ = 1 :=
  mul_eq_one_comm.mp tfim2CohTransposeBasis_conjTranspose_mul

/-- A positive-definite conjugated block transports back to all four original coordinates. -/
theorem tfim2Coh_posDef_of_conjugate {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : (tfim2CohTransposeBasisᴴ * M * tfim2CohTransposeBasis).PosDef) : M.PosDef := by
  have hinj : Function.Injective tfim2CohTransposeBasisᴴ.mulVec := by
    intro v w hvw
    have h := congrArg (fun z => tfim2CohTransposeBasis *ᵥ z) hvw
    simpa only [Matrix.mulVec_mulVec, tfim2CohTransposeBasis_mul_conjTranspose,
      Matrix.one_mulVec] using h
  have hp := hM.conjTranspose_mul_mul_same hinj
  have heq : tfim2CohTransposeBasisᴴᴴ *
        (tfim2CohTransposeBasisᴴ * M * tfim2CohTransposeBasis) *
        tfim2CohTransposeBasisᴴ = M := by
    rw [Matrix.conjTranspose_conjTranspose]
    calc
      _ = (tfim2CohTransposeBasis * tfim2CohTransposeBasisᴴ) * M *
          (tfim2CohTransposeBasis * tfim2CohTransposeBasisᴴ) := by noncomm_ring
      _ = M := by rw [tfim2CohTransposeBasis_mul_conjTranspose, one_mul, mul_one]
  rwa [heq] at hp

end QuantumAlgorithmResearch.GibbsParentHamiltonian

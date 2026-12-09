module

public import Qatlib.Concepts.TrotterFormula.LieStrang.HermitianEvolutionStability
public import Qatlib.Concepts.TrotterFormula.GeneralOrder.ConjugationCommutatorExpansion

@[expose] public section

/-! Skew matrix exponentials have dimension-independent stability and
commutator bounds at all signed real times, including empty finite indices. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem imaginary_skew_isHermitian {I : Type*}
    [_finiteI : Fintype I] [_decidableI : DecidableEq I]
    (X : Matrix I I ℂ) (hX : Xᴴ = -X) : (Complex.I • X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hX]
  simp

private theorem imaginary_skew_evolution {I : Type*} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (t : ℝ) :
    HamiltonianEvolution (Complex.I • X) t = NormedSpace.exp (t • X) := by
  unfold HamiltonianEvolution
  congr 1
  rw [smul_smul]
  have hc : (-Complex.I * (t : ℂ)) * Complex.I = (t : ℂ) := by
    calc
      _ = -(Complex.I * Complex.I) * (t : ℂ) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hc]
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

/-- The frozen noncommuting Hermitian stability bound applies to iX and iY.
No matrix commutation or dimension positivity is required. -/
theorem skew_exp_lipschitz {I : Type*} [Fintype I] [DecidableEq I]
    (X Y : Matrix I I ℂ) (t : ℝ) (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    ‖NormedSpace.exp (t • X) - NormedSpace.exp (t • Y)‖ ≤ |t| * ‖X-Y‖ := by
  have h := hermitian_evolution_noncommuting_stability_fintype
    (Complex.I • X) (Complex.I • Y) t
    (imaginary_skew_isHermitian X hX) (imaginary_skew_isHermitian Y hY)
  have hn : ‖Complex.I • X - Complex.I • Y‖ = ‖X-Y‖ := by
    rw [← smul_sub, norm_smul, Complex.norm_I, one_mul]
  rw [imaginary_skew_evolution, imaginary_skew_evolution, hn] at h
  exact h

private theorem skew_conjugation_linear_bound {I : Type} [Fintype I] [DecidableEq I]
    (X Q : Matrix I I ℂ) (t : ℝ) (hX : Xᴴ = -X) :
    ‖pfConjExp X Q t-Q‖ ≤ |t| * ‖X*Q-Q*X‖ := by
  have h := pf_conjugation_single_skew X Q 1 t hX
  simpa [pfTaylorBefore, pfConjExp, pfAdPower_succ, pfComm, mul_comm] using! h

/-- The other matrix is arbitrary. Multiplication by the unitary exponential
does not inflate the source's order-one conjugation remainder. -/
theorem skew_exp_matrix_commutator_bound {I : Type} [Fintype I] [DecidableEq I]
    (X Q : Matrix I I ℂ) (t : ℝ) (hX : Xᴴ = -X) :
    ‖NormedSpace.exp (t • X)*Q-Q*NormedSpace.exp (t • X)‖ ≤
      |t| * ‖X*Q-Q*X‖ := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hi : NormedSpace.exp ((-t) • X) * NormedSpace.exp (t • X) = 1 := by
    rw [neg_smul, ← NormedSpace.exp_add_of_commute ((Commute.refl (t • X)).neg_left),
      neg_add_cancel, NormedSpace.exp_zero]
  have he : NormedSpace.exp (t • X)*Q-Q*NormedSpace.exp (t • X) =
      (pfConjExp X Q t-Q)*NormedSpace.exp (t • X) := by
    symm
    unfold pfConjExp
    calc
      _ = NormedSpace.exp (t • X)*Q*
          (NormedSpace.exp ((-t) • X)*NormedSpace.exp (t • X)) -
          Q*NormedSpace.exp (t • X) := by noncomm_ring
      _ = _ := by rw [hi, mul_one]
  have hU : ‖NormedSpace.exp (t • X)‖ ≤ 1 :=
    l2_norm_unitary_le_one (general_trotter_exp_unitary X t hX)
  rw [he]
  calc
    _ ≤ ‖pfConjExp X Q t-Q‖ * ‖NormedSpace.exp (t • X)‖ := norm_mul_le _ _
    _ ≤ ‖pfConjExp X Q t-Q‖ * 1 :=
      mul_le_mul_of_nonneg_left hU (norm_nonneg _)
    _ ≤ |t| * ‖X*Q-Q*X‖ := by
      simpa only [mul_one] using! skew_conjugation_linear_bound X Q t hX

/-- Two applications of the skew conjugation remainder bound control the
exponential commutator without a norm of H or D in an exponential. -/
theorem skew_exp_commutator_bound {I : Type} [Fintype I] [DecidableEq I]
    (D H : Matrix I I ℂ) (a b : ℝ) (hD : Dᴴ = -D) (hH : Hᴴ = -H) :
    ‖NormedSpace.exp (a • D)*NormedSpace.exp (b • H) -
      NormedSpace.exp (b • H)*NormedSpace.exp (a • D)‖ ≤
      |a| * |b| * ‖H*D-D*H‖ := by
  have hDa := skew_exp_matrix_commutator_bound D H a hD
  have hHb := skew_exp_matrix_commutator_bound H (NormedSpace.exp (a • D)) b hH
  calc
    _ = ‖NormedSpace.exp (b • H)*NormedSpace.exp (a • D) -
        NormedSpace.exp (a • D)*NormedSpace.exp (b • H)‖ := norm_sub_rev _ _
    _ ≤ |b| * ‖H*NormedSpace.exp (a • D)-NormedSpace.exp (a • D)*H‖ := hHb
    _ = |b| * ‖NormedSpace.exp (a • D)*H-H*NormedSpace.exp (a • D)‖ := by
      rw [norm_sub_rev (H*NormedSpace.exp (a • D)) (NormedSpace.exp (a • D)*H)]
    _ ≤ |b| * (|a| * ‖D*H-H*D‖) := mul_le_mul_of_nonneg_left hDa (abs_nonneg b)
    _ = _ := by rw [norm_sub_rev (D*H) (H*D)]; ring

#print axioms skew_exp_lipschitz
#print axioms skew_exp_matrix_commutator_bound
#print axioms skew_exp_commutator_bound
end TrotterNonquadraticResearch

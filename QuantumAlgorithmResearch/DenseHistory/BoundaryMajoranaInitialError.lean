import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaBaseState
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTaylorAverage
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEBootstrap
set_option backward.isDefEq.respectTransparency false
/-!
Actual materialized rational Taylor-and-floor seed versus the true exponential
and normalized integral average. The matrix and vector rounding terms are
respectively d/2^p and (d+1)/2^p. Each is followed by the genuine analytic
Taylor half-grid tail 1/(2*2^p); the vector tail uses the actual source norm
bound. In particular the seed error is not claimed to be at most rho alone.
The common initial bootstrap budget is budget d p 0 = 4*rho d p.

The constructor is exactly BaseState.produce and reads no exp/integral value.
The small input-matrix norm and the Euclidean source unit bound are legitimate
generic middle-layer hypotheses, not original-input success certificates.
No seed-error law is an input. An actual original-chain adapter must still
discharge these hypotheses. Signed time is already incorporated into A;
there is no division by time or generator. Dimension/precision zero and
zero source are total. No full bootstrap, final integral or CPU claim is
asserted.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaInitialError

open Matrix
open BoundaryMajoranaTaylorTable (MatrixTable VectorTable)
open BoundaryMajoranaDyadicRoundNorm (realMatrix realVector)
open BoundaryMajoranaDoublingStability (vectorNorm vectorNorm_sub_triangle rho rho_nonneg)
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {d : ℕ}

private theorem vectorNorm_sub_rev (u v : Fin d → ℝ) :
    vectorNorm (u-v)=vectorNorm (v-u) :=
  norm_sub_rev (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)

/-- Analytic error of the SAME exact stored Taylor matrix, before flooring. -/
theorem taylor_matrix_error (A : MatrixTable d) (source : VectorTable d) (p : ℕ)
    (hA : ‖BoundaryMajoranaBaseState.inputRealMatrix A‖ ≤ 1/2) :
    ‖BoundaryMajoranaBaseState.exactMatrix (BoundaryMajoranaBaseState.taylor A source p)-
      BoundaryMajoranaExactDoubling.evolution (BoundaryMajoranaBaseState.inputRealMatrix A) 1‖ ≤
        1/(2*(2 : ℝ)^p) := by
  rw [BoundaryMajoranaBaseState.taylor_E_real]
  change ‖BoundaryMajoranaRealTaylor.taylorSum (BoundaryMajoranaBaseState.inputRealMatrix A) (p+2)-
    NormedSpace.exp ((1 : ℝ) • BoundaryMajoranaBaseState.inputRealMatrix A)‖ ≤ _
  rw [one_smul,norm_sub_rev]
  exact BoundaryMajoranaRealTaylor.exp_taylor_half _ p hA

/-- Analytic error of the SAME exact stored factorial-average vector. -/
theorem taylor_vector_error (A : MatrixTable d) (source : VectorTable d) (p : ℕ)
    (hA : ‖BoundaryMajoranaBaseState.inputRealMatrix A‖ ≤ 1/2)
    (hs : ‖(WithLp.toLp 2 (BoundaryMajoranaBaseState.inputRealSource source) :
      EuclideanSpace ℝ (Fin d))‖ ≤ 1) :
    vectorNorm (BoundaryMajoranaBaseState.exactVector (BoundaryMajoranaBaseState.taylor A source p)-
      BoundaryMajoranaExactDoubling.average (BoundaryMajoranaBaseState.inputRealMatrix A) 1
        (BoundaryMajoranaBaseState.inputRealSource source)) ≤ 1/(2*(2 : ℝ)^p) := by
  have ht : vectorNorm
      (BoundaryMajoranaExactDoubling.average (BoundaryMajoranaBaseState.inputRealMatrix A) 1
        (BoundaryMajoranaBaseState.inputRealSource source)-
        BoundaryMajoranaBaseState.exactVector (BoundaryMajoranaBaseState.taylor A source p)) ≤
      (1/(2*(2 : ℝ)^p))*vectorNorm (BoundaryMajoranaBaseState.inputRealSource source) := by
    simpa only [BoundaryMajoranaBaseState.taylor_a_real,
      BoundaryMajoranaTaylorAverage.averagePolynomial,vectorNorm] using
      BoundaryMajoranaTaylorAverage.average_taylor_error
        (BoundaryMajoranaBaseState.inputRealMatrix A) p (BoundaryMajoranaBaseState.inputRealSource source) hA
  rw [vectorNorm_sub_rev]
  calc
    _ ≤ (1/(2*(2 : ℝ)^p))*vectorNorm (BoundaryMajoranaBaseState.inputRealSource source) := ht
    _ ≤ (1/(2*(2 : ℝ)^p))*1 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1/(2*(2 : ℝ)^p) := mul_one _

/-- Actual signed-floor seed, retaining BOTH matrix rounding and Taylor tail. -/
theorem matrix_initial_error (A : MatrixTable d) (source : VectorTable d) (p : ℕ)
    (hA : ‖BoundaryMajoranaBaseState.inputRealMatrix A‖ ≤ 1/2) :
    ‖realMatrix p (BoundaryMajoranaBaseState.produce A source p)-
      BoundaryMajoranaExactDoubling.evolution (BoundaryMajoranaBaseState.inputRealMatrix A) 1‖ ≤
        (d : ℝ)/(2 : ℝ)^p+1/(2*(2 : ℝ)^p) := by
  calc
    _ ≤ ‖realMatrix p (BoundaryMajoranaBaseState.produce A source p)-
        BoundaryMajoranaBaseState.exactMatrix (BoundaryMajoranaBaseState.taylor A source p)‖+
        ‖BoundaryMajoranaBaseState.exactMatrix (BoundaryMajoranaBaseState.taylor A source p)-
          BoundaryMajoranaExactDoubling.evolution (BoundaryMajoranaBaseState.inputRealMatrix A) 1‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (BoundaryMajoranaBaseState.produce_matrix_round_norm A source p)
      (taylor_matrix_error A source p hA)

/-- Actual signed-floor seed, retaining (d+1)/S PLUS the Taylor half-grid. -/
theorem vector_initial_error (A : MatrixTable d) (source : VectorTable d) (p : ℕ)
    (hA : ‖BoundaryMajoranaBaseState.inputRealMatrix A‖ ≤ 1/2)
    (hs : ‖(WithLp.toLp 2 (BoundaryMajoranaBaseState.inputRealSource source) :
      EuclideanSpace ℝ (Fin d))‖ ≤ 1) :
    vectorNorm (realVector p (BoundaryMajoranaBaseState.produce A source p)-
      BoundaryMajoranaExactDoubling.average (BoundaryMajoranaBaseState.inputRealMatrix A) 1
        (BoundaryMajoranaBaseState.inputRealSource source)) ≤
      ((d : ℝ)+1)/(2 : ℝ)^p+1/(2*(2 : ℝ)^p) := by
  calc
    _ ≤ vectorNorm (realVector p (BoundaryMajoranaBaseState.produce A source p)-
        BoundaryMajoranaBaseState.exactVector (BoundaryMajoranaBaseState.taylor A source p))+
        vectorNorm (BoundaryMajoranaBaseState.exactVector (BoundaryMajoranaBaseState.taylor A source p)-
          BoundaryMajoranaExactDoubling.average (BoundaryMajoranaBaseState.inputRealMatrix A) 1
            (BoundaryMajoranaBaseState.inputRealSource source)) := vectorNorm_sub_triangle _ _ _
    _ ≤ _ := add_le_add (BoundaryMajoranaBaseState.produce_vector_round_norm A source p)
      (taylor_vector_error A source p hA hs)

/-- Why the common initial budget is 4 rho, rather than rho. -/
theorem rounding_plus_tail_le_budget (d p : ℕ) :
    ((d : ℝ)+1)/(2 : ℝ)^p+1/(2*(2 : ℝ)^p) ≤
      BoundaryMajoranaODEBootstrap.budget d p 0 := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hS : (0 : ℝ) < (2 : ℝ)^p := by positivity
  have ht : 1/(2*(2 : ℝ)^p) ≤ rho d p := by
    unfold rho
    apply (div_le_div_iff₀ (by positivity) hS).mpr
    nlinarith [mul_nonneg hd hS.le]
  have hr := rho_nonneg d p
  change rho d p+1/(2*(2 : ℝ)^p) ≤ (4 : ℝ)^(0+1)*rho d p
  norm_num only [zero_add,pow_one]
  linarith

/-- Actual seed errors for the existing bootstrap, with no supplied error law. -/
theorem initial_errors (A : MatrixTable d) (source : VectorTable d) (p : ℕ)
    (hA : ‖BoundaryMajoranaBaseState.inputRealMatrix A‖ ≤ 1/2)
    (hs : ‖(WithLp.toLp 2 (BoundaryMajoranaBaseState.inputRealSource source) :
      EuclideanSpace ℝ (Fin d))‖ ≤ 1) :
    ‖realMatrix p (BoundaryMajoranaBaseState.produce A source p)-
      BoundaryMajoranaExactDoubling.evolution (BoundaryMajoranaBaseState.inputRealMatrix A) 1‖ ≤
      BoundaryMajoranaODEBootstrap.budget d p 0 ∧
    vectorNorm (realVector p (BoundaryMajoranaBaseState.produce A source p)-
      BoundaryMajoranaExactDoubling.average (BoundaryMajoranaBaseState.inputRealMatrix A) 1
        (BoundaryMajoranaBaseState.inputRealSource source)) ≤
      BoundaryMajoranaODEBootstrap.budget d p 0 := by
  constructor
  · have hd : (d : ℝ)/(2 : ℝ)^p ≤ ((d : ℝ)+1)/(2 : ℝ)^p :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact (matrix_initial_error A source p hA).trans
      ((add_le_add hd le_rfl).trans (rounding_plus_tail_le_budget d p))
  · exact (vector_initial_error A source p hA hs).trans (rounding_plus_tail_le_budget d p)

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaInitialError

import QuantumAlgorithmResearch.CouplingWarmStart.CenteredChi
import Mathlib.Analysis.Matrix.PosDef
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace
/-!
# Explicit trace upper bounds for the centered input

The norm bound uses the real spectrum of a positive matrix in the Euclidean
operator norm. The scalar expansion retains all complex matrix coordinates.
-/
set_option autoImplicit false
open Matrix
open QuantumAlgorithmResearch.CouplingWarmStart
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.CouplingWarmStart
noncomputable section
variable {N : ℕ}
local instance : CStarAlgebra (Operator N) where

/-- Operator norm, not HermitianMat/Frobenius norm. -/
private theorem euclidean_operator_norm_le_trace (A : Operator N) (hA : A.PosSemidef) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) A‖ ≤ (Matrix.trace A).re := by
  cases N with
  | zero =>
      have hz : A = 0 := by ext i; exact Fin.elim0 i
      simp [hz]
  | succ k =>
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      have hmem : ‖A‖ ∈ spectrum ℝ A :=
        CStarAlgebra.norm_mem_spectrum_of_nonneg A hA.nonneg
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
      obtain ⟨i, hi⟩ := hmem
      have ht : (Matrix.trace A).re = ∑ j, hA.isHermitian.eigenvalues j := by
        rw [hA.isHermitian.trace_eq_sum_eigenvalues]
        simp
      rw [ht, ← hi]
      exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- The actual centered-input Euclidean norm is bounded by its full trace. -/
theorem couplingChi_le_centered_trace (π : Fin N → ℝ) (ρ : Operator N)
    (hρ : ρ.PosSemidef) :
    couplingChi π ρ ≤ (Matrix.trace (couplingCenteredInput π ρ)).re := by
  exact euclidean_operator_norm_le_trace _ (couplingCenteredInput_positive π ρ hρ)


private theorem trace_centering (A : Operator N) :
    Matrix.trace (couplingCentering N * A * couplingCentering N) =
      Matrix.trace A - (N : ℂ)⁻¹ * ∑ i, ∑ j, A i j := by
  calc
    _ = Matrix.trace (A * couplingCentering N * couplingCentering N) :=
      (Matrix.trace_mul_cycle A (couplingCentering N) (couplingCentering N)).symm
    _ = Matrix.trace (A * couplingCentering N) := by
      rw [Matrix.mul_assoc, couplingCentering_idempotent]
    _ = _ := by
      rw [couplingCentering, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
      congr 1
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
        ← Finset.sum_mul]
      ring

/-- The exact full complex trace of the centered inverse-stationary input. -/
theorem couplingCenteredInput_trace (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (ρ : Operator N) :
    Matrix.trace (couplingCenteredInput π ρ) =
      (∑ i, ρ i i / (π i : ℂ)) -
        (N : ℂ)⁻¹ * ∑ i, ∑ j, ρ i j / stationaryWeight π i j := by
  rw [couplingCenteredInput, trace_centering]
  simp only [Matrix.trace, Matrix.diag, couplingUnweight, stationaryWeight_diag π hπ]

/-- An explicit scalar trace parameter retaining every off-diagonal entry.
Obtaining and representing its input data is not free access. -/
def couplingTraceParameter (π : Fin N → ℝ) (ρ : Operator N) : ℝ :=
  (∑ i, (ρ i i).re / π i) -
    (N : ℝ)⁻¹ * (∑ i, ∑ j, ρ i j / stationaryWeight π i j).re

theorem couplingCenteredInput_trace_re (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (ρ : Operator N) :
    (Matrix.trace (couplingCenteredInput π ρ)).re = couplingTraceParameter π ρ := by
  rw [couplingCenteredInput_trace π hπ]
  have hn : (N : ℂ)⁻¹ = ((N : ℝ)⁻¹ : ℂ) := by simp
  simp [couplingTraceParameter, hn, Complex.mul_re]

theorem couplingChi_le_traceParameter (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (ρ : Operator N) (hρ : ρ.PosSemidef) :
    couplingChi π ρ ≤ couplingTraceParameter π ρ := by
  rw [← couplingCenteredInput_trace_re π hπ]
  exact couplingChi_le_centered_trace π ρ hρ

theorem couplingTraceParameter_nonneg (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (ρ : Operator N) (hρ : ρ.PosSemidef) : 0 ≤ couplingTraceParameter π ρ :=
  (couplingChi_nonneg π ρ).trans (couplingChi_le_traceParameter π hπ ρ hρ)

/-- The explicit scalar upper bound supplies the actual centered certificate. -/
theorem couplingTraceParameter_certificate (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (ρ : Operator N) (hρ : ρ.PosSemidef) :
    ((couplingTraceParameter π ρ : ℂ) • couplingCentering N -
      couplingCenteredInput π ρ).PosSemidef :=
  (couplingChi_le_iff π ρ hρ _ (couplingTraceParameter_nonneg π hπ ρ hρ)).mp
    (couplingChi_le_traceParameter π hπ ρ hρ)

/-- The explicit trace parameter controls the same original channel. -/
theorem couplingTraceParameter_trace_bound (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (m : ℕ) :
    Matrix.traceNorm (couplingIterate π C m ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (couplingTraceParameter π ρ * stationaryMeanSurvival π C m) :=
  centered_coupling_trace_bound π hπ hπSum P C hC hmarginal hCP hswap hstat
    ρ hρ (couplingTraceParameter π ρ)
    (couplingTraceParameter_certificate π (fun i => (hπ i).le) ρ hρ.1) m

/-- The explicit trace parameter controls the same original channel. -/
theorem couplingTraceParameter_trace_bound_of_survival
    (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (m : ℕ) (s : ℝ) (hsurvival : ∀ i j, survival C m i j ≤ s) :
    Matrix.traceNorm (couplingIterate π C m ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (couplingTraceParameter π ρ * s) :=
  centered_coupling_trace_bound_of_survival π hπ hπSum P C hC hmarginal hCP hswap hstat
    ρ hρ (couplingTraceParameter π ρ)
    (couplingTraceParameter_nonneg π (fun i => (hπ i).le) ρ hρ.1)
    (couplingTraceParameter_certificate π (fun i => (hπ i).le) ρ hρ.1) m s hsurvival

end
end QuantumAlgorithmResearch.CouplingWarmStart

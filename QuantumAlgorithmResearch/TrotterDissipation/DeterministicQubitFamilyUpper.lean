module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamilyBasic
public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamilyScalar
public import Qatlib.Concepts.MbqcFlow.FlowDecision.DiagonalTraceDistance
public import Mathlib.Tactic.LinearCombination
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
public import Qatlib.Foundations.MixedFidelity.TraceNormRankBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.MixedFidelity.TraceNormRankBound
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MbqcFlow.FlowDecision

/-! # Sharp deterministic approximation attained for every diagonal qubit target

The actual two-Kraus channel is bounded in the actual half trace norm for
all complex pure inputs and every κ ≥ 1, including κ=1. The ket-zero input
attains the sharp error. All matrix and scalar certificates are proved here
or by the shared family scalar theorem; none is a final caller premise.
Fixed source: an earlier research draft, commit 3f702397.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily
open Matrix

private theorem mul_star_norm (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℝ) := by
  simpa only [starRingEnd_apply, Complex.normSq_eq_norm_sq] using Complex.mul_conj z

private theorem channel_output (κ : ℝ) (hκ : 1 ≤ κ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    (channel κ hκ).map (outerProduct ψ) =
      !![(((1 - sharpError κ) * ‖ψ 0‖ ^ 2 : ℝ) : ℂ),
          (keepAmplitude κ : ℂ) * (ψ 0 * star (ψ 1));
        (keepAmplitude κ : ℂ) * (ψ 1 * star (ψ 0)),
          ((‖ψ 1‖ ^ 2 + sharpError κ * ‖ψ 0‖ ^ 2 : ℝ) : ℂ)] := by
  rw [channel, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.forget_apply]
  simp only [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch, Fin.sum_univ_two]
  have hs : (Real.sqrt (sharpError κ) : ℂ) ^ 2 = (sharpError κ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sharpError_nonneg κ hκ)
  have hc : (keepAmplitude κ : ℂ) ^ 2 = 1 - (sharpError κ : ℂ) := by
    exact_mod_cast (show keepAmplitude κ ^ 2 = 1 - sharpError κ by
      linarith [amplitude_completeness κ hκ])
  have h0 : ψ 0 * (starRingEnd ℂ) (ψ 0) = (‖ψ 0‖ : ℂ) ^ 2 := by
    simpa only [starRingEnd_apply, Complex.ofReal_pow] using mul_star_norm (ψ 0)
  have h1 : ψ 1 * (starRingEnd ℂ) (ψ 1) = (‖ψ 1‖ : ℂ) ^ 2 := by
    simpa only [starRingEnd_apply, Complex.ofReal_pow] using mul_star_norm (ψ 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kraus, outerProduct_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.single]
  all_goals ring_nf
  · rw [hc]
    linear_combination (1 - (sharpError κ : ℂ)) * h0
  · rw [hs]
    linear_combination h1 + (sharpError κ : ℂ) * h0

private theorem traceless_qubit_traceNorm_sq_le (x : ℝ) (y : ℂ) :
    (Matrix.traceNorm (!![(x : ℂ), y; star y, -(x : ℂ)] : Operator 2)) ^ 2
      ≤ 4 * (x ^ 2 + ‖y‖ ^ 2) := by
  let X : Operator 2 := !![(x : ℂ), y; star y, -(x : ℂ)]
  have ht : ((Xᴴ * X).trace).re = 2 * (x ^ 2 + ‖y‖ ^ 2) := by
    simp [X, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hr : (X.rank : ℝ) ≤ 2 := by
    exact_mod_cast Matrix.rank_le_width X
  have hbound := traceNorm_sq_le_rank_hilbertSchmidt X
  rw [ht] at hbound
  exact hbound.trans (by nlinarith [sq_nonneg x, sq_nonneg ‖y‖])

private theorem target_output (κ : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    targetDensity κ ψ =
      !![((‖ψ 0‖ ^ 2 / targetMass κ ψ : ℝ) : ℂ),
          (κ : ℂ) * (ψ 0 * star (ψ 1)) * ((targetMass κ ψ)⁻¹ : ℂ);
        (κ : ℂ) * (ψ 1 * star (ψ 0)) * ((targetMass κ ψ)⁻¹ : ℂ),
          ((κ ^ 2 * ‖ψ 1‖ ^ 2 / targetMass κ ψ : ℝ) : ℂ)] := by
  have h0 : ψ 0 * (starRingEnd ℂ) (ψ 0) = (‖ψ 0‖ : ℂ) ^ 2 := by
    simpa only [starRingEnd_apply, Complex.ofReal_pow] using mul_star_norm (ψ 0)
  have h1 : ψ 1 * (starRingEnd ℂ) (ψ 1) = (‖ψ 1‖ : ℂ) ^ 2 := by
    simpa only [starRingEnd_apply, Complex.ofReal_pow] using mul_star_norm (ψ 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [targetDensity, targetMatrix, outerProduct_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.diagonal_apply]
  all_goals ring_nf
  · linear_combination ((targetMass κ ψ : ℂ)⁻¹) * h0
  · linear_combination (κ : ℂ) ^ 2 * (targetMass κ ψ : ℂ)⁻¹ * h1

private def errorDiagonal (κ a : ℝ) : ℝ :=
  (1 - sharpError κ) * a - a / (κ ^ 2 - (κ ^ 2 - 1) * a)

private def errorOffDiagonal (κ : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) : ℂ :=
  (ψ 0 * star (ψ 1)) *
    ((keepAmplitude κ - κ / (κ ^ 2 - (κ ^ 2 - 1) * ‖ψ 0‖ ^ 2) : ℝ) : ℂ)

private theorem error_matrix (κ : ℝ) (hκ : 1 ≤ κ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    (channel κ hκ).map (outerProduct ψ) - targetDensity κ ψ =
      !![(errorDiagonal κ (‖ψ 0‖ ^ 2) : ℂ), errorOffDiagonal κ ψ;
          star (errorOffDiagonal κ ψ), -(errorDiagonal κ (‖ψ 0‖ ^ 2) : ℂ)] := by
  rw [channel_output, target_output, targetMass_eq_parameter κ ψ hψ]
  have hm := normalized_mass ψ hψ
  have hb : ‖ψ 1‖ ^ 2 = 1 - ‖ψ 0‖ ^ 2 := by linarith
  have hd : κ ^ 2 - (κ ^ 2 - 1) * ‖ψ 0‖ ^ 2 ≠ 0 := by
    rw [← targetMass_eq_parameter κ ψ hψ]
    exact (targetMass_pos κ hκ ψ hψ).ne'
  have hdc : (κ : ℂ) ^ 2 - ((κ : ℂ) ^ 2 - 1) * (‖ψ 0‖ : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [errorDiagonal, errorOffDiagonal, Matrix.sub_apply, hb]
  all_goals field_simp [hdc]
  all_goals ring_nf
  have hdc' : (‖ψ 0‖ : ℂ) ^ 2 - (‖ψ 0‖ : ℂ) ^ 2 * (κ : ℂ) ^ 2 +
      (κ : ℂ) ^ 2 ≠ 0 := by
    convert hdc using 1
    ring
  have hi := mul_inv_cancel₀ hdc'
  linear_combination -hi

private theorem errorOffDiagonal_norm_sq (κ : ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    ‖errorOffDiagonal κ ψ‖ ^ 2 =
      ‖ψ 0‖ ^ 2 * (1 - ‖ψ 0‖ ^ 2) *
        (keepAmplitude κ - κ / (κ ^ 2 - (κ ^ 2 - 1) * ‖ψ 0‖ ^ 2)) ^ 2 := by
  have hm := normalized_mass ψ hψ
  have hb : ‖ψ 1‖ ^ 2 = 1 - ‖ψ 0‖ ^ 2 := by linarith
  simp only [errorOffDiagonal, norm_mul, norm_star, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, hb]

private theorem explicit_family_error_le_of_scalar_bound
    (κ : ℝ) (hκ : 1 ≤ κ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (hs : ((1 - sharpError κ) * ‖ψ 0‖ ^ 2 -
        ‖ψ 0‖ ^ 2 / (κ ^ 2 - (κ ^ 2 - 1) * ‖ψ 0‖ ^ 2)) ^ 2 +
        ‖ψ 0‖ ^ 2 * (1 - ‖ψ 0‖ ^ 2) *
          (keepAmplitude κ - κ / (κ ^ 2 - (κ ^ 2 - 1) * ‖ψ 0‖ ^ 2)) ^ 2
        ≤ sharpError κ ^ 2) :
    approximationError κ (channel κ hκ) ψ ≤ sharpError κ := by
  have hb := traceless_qubit_traceNorm_sq_le (errorDiagonal κ (‖ψ 0‖ ^ 2))
    (errorOffDiagonal κ ψ)
  rw [errorOffDiagonal_norm_sq κ ψ hψ] at hb
  unfold approximationError
  rw [error_matrix κ hκ ψ hψ]
  dsimp only [errorDiagonal] at hb ⊢
  have he := sharpError_nonneg κ hκ
  nlinarith

private theorem explicit_family_error_ket_zero_lower (κ : ℝ) (hκ : 1 ≤ κ) :
    sharpError κ ≤ approximationError κ (channel κ hκ) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) := by
  have hl := pure_population_error_le κ hκ (channel κ hκ)
    (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (normalized_ket 0)
  rw [channel_output, target_population_zero, targetMass_eq] at hl
  simpa [ket_apply, abs_of_nonneg (sharpError_nonneg κ hκ)] using hl

theorem explicit_family_error_ket_zero (κ : ℝ) (hκ : 1 ≤ κ) :
    approximationError κ (channel κ hκ) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) = sharpError κ := by
  apply le_antisymm _ (explicit_family_error_ket_zero_lower κ hκ)
  apply explicit_family_error_le_of_scalar_bound κ hκ _ (normalized_ket 0)
  simp

theorem explicit_family_error_le (κ : ℝ) (hκ : 1 ≤ κ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    approximationError κ (channel κ hκ) ψ ≤ sharpError κ := by
  apply explicit_family_error_le_of_scalar_bound κ hκ ψ hψ
  apply scalar_error_sq_le κ (‖ψ 0‖ ^ 2) hκ (sq_nonneg _)
  nlinarith [normalized_mass ψ hψ, sq_nonneg ‖ψ 1‖]

theorem explicit_family_optimal_error : ExplicitFamilyOptimalSpecification := by
  intro κ hκ
  exact ⟨explicit_family_error_le κ hκ,
    Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2), normalized_ket 0, explicit_family_error_ket_zero κ hκ⟩


end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily

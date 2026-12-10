module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitBasic
public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitScalar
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

/-!
# Attainment of the sharp deterministic single-copy qubit error

The actual two-Kraus CPTP channel has worst half trace distance exactly 1/9
from the normalized diag(1, sqrt 2) target on all complex pure qubit inputs.
The proof expands both actual matrices, bounds their true trace norm by rank
and Hilbert--Schmidt norm, and consumes the exact nonnegative scalar residual.
The ket-zero input attains the bound by a population measurement.

Source: an earlier research draft, commit 3f702397.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit
open Matrix

private theorem mul_star_norm (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℝ) := by
  simpa only [starRingEnd_apply, Complex.normSq_eq_norm_sq] using Complex.mul_conj z

private theorem channel_output (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    channel.map (outerProduct ψ) =
      !![(((8 / 9 : ℝ) * ‖ψ 0‖ ^ 2 : ℝ) : ℂ),
          (2 * (Real.sqrt 2 : ℂ) / 3) * (ψ 0 * star (ψ 1));
        (2 * (Real.sqrt 2 : ℂ) / 3) * (ψ 1 * star (ψ 0)),
          ((‖ψ 1‖ ^ 2 + (1 / 9 : ℝ) * ‖ψ 0‖ ^ 2 : ℝ) : ℂ)] := by
  rw [channel, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.forget_apply]
  simp only [instrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch, Fin.sum_univ_two]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h8 : (Real.sqrt 8 : ℂ) = 2 * (Real.sqrt 2 : ℂ) := by
    have hr : Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_nonneg (8 : ℝ), Real.sqrt_nonneg (2 : ℝ)]
    exact_mod_cast hr
  have h8sq : (Real.sqrt 8 : ℂ) ^ 2 = 8 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)
  have hs9 : (Real.sqrt 9 : ℂ) = 3 := by
    have hsq : (Real.sqrt (9 : ℝ)) ^ 2 = 9 := Real.sq_sqrt (by norm_num)
    have hnonneg : 0 ≤ Real.sqrt (9 : ℝ) := Real.sqrt_nonneg _
    have hs9r : Real.sqrt (9 : ℝ) = 3 := by nlinarith
    exact_mod_cast hs9r
  have h0 : ψ 0 * (starRingEnd ℂ) (ψ 0) = (‖ψ 0‖ : ℂ) ^ 2 := by
    simpa only [starRingEnd_apply, Complex.ofReal_pow] using mul_star_norm (ψ 0)
  have h1 : ψ 1 * (starRingEnd ℂ) (ψ 1) = (‖ψ 1‖ : ℂ) ^ 2 := by
    simpa only [starRingEnd_apply, Complex.ofReal_pow] using mul_star_norm (ψ 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kraus, outerProduct_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.single]
  all_goals ring_nf
  · rw [h8sq]
    rw [hs9]
    norm_num
    linear_combination (8 / 9 : ℂ) * h0
  · left
    rw [h8]
    rw [hs9]
    norm_num
    ring
  · rw [h8]
    rw [hs9]
    norm_num
    ring
  · norm_num [map_ofNat]
    linear_combination h1 + (1 / 9 : ℂ) * h0

private theorem traceless_qubit_traceNorm_sq_le (x : ℝ) (y : ℂ) :
    (Matrix.traceNorm (!![(x : ℂ), y; star y, -(x : ℂ)] : Operator 2)) ^ 2
      ≤ 4 * (x ^ 2 + ‖y‖ ^ 2) := by
  let X : Operator 2 := !![(x : ℂ), y; star y, -(x : ℂ)]
  have ht : ((Xᴴ * X).trace).re = 2 * (x ^ 2 + ‖y‖ ^ 2) := by
    simp [X, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have hr : (X.rank : ℝ) ≤ 2 := by
    exact_mod_cast Matrix.rank_le_width X
  have hbound := traceNorm_sq_le_rank_hilbertSchmidt X
  rw [ht] at hbound
  exact hbound.trans (by nlinarith [sq_nonneg x, sq_nonneg ‖y‖])

private theorem target_output (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    targetDensity ψ =
      !![((‖ψ 0‖ ^ 2 / targetMass ψ : ℝ) : ℂ),
          (Real.sqrt 2 : ℂ) * (ψ 0 * star (ψ 1)) * ((targetMass ψ)⁻¹ : ℂ);
        (Real.sqrt 2 : ℂ) * (ψ 1 * star (ψ 0)) * ((targetMass ψ)⁻¹ : ℂ),
          ((2 * ‖ψ 1‖ ^ 2 / targetMass ψ : ℝ) : ℂ)] := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h0 : ψ 0 * (starRingEnd ℂ) (ψ 0) = (‖ψ 0‖ : ℂ) ^ 2 := by
    simpa only [starRingEnd_apply, Complex.ofReal_pow] using mul_star_norm (ψ 0)
  have h1 : ψ 1 * (starRingEnd ℂ) (ψ 1) = (‖ψ 1‖ : ℂ) ^ 2 := by
    simpa only [starRingEnd_apply, Complex.ofReal_pow] using mul_star_norm (ψ 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [targetDensity, targetMatrix, outerProduct_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.diagonal_apply]
  all_goals ring_nf
  · linear_combination ((targetMass ψ : ℂ)⁻¹) * h0
  · rw [hs]
    linear_combination (2 * (targetMass ψ : ℂ)⁻¹) * h1

private def errorDiagonal (a : ℝ) : ℝ := 8 * a / 9 - a / (2 - a)
private def errorOffDiagonal (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) : ℂ :=
  (Real.sqrt 2 : ℂ) * (ψ 0 * star (ψ 1)) *
    (((2 / 3 : ℝ) - (2 - ‖ψ 0‖ ^ 2)⁻¹ : ℝ) : ℂ)

private theorem error_matrix (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    channel.map (outerProduct ψ) - targetDensity ψ =
      !![(errorDiagonal (‖ψ 0‖ ^ 2) : ℂ), errorOffDiagonal ψ;
          star (errorOffDiagonal ψ), -(errorDiagonal (‖ψ 0‖ ^ 2) : ℂ)] := by
  rw [channel_output, target_output, targetMass_eq_two_sub ψ hψ]
  have hm := normalized_mass ψ hψ
  have hb : ‖ψ 1‖ ^ 2 = 1 - ‖ψ 0‖ ^ 2 := by linarith
  have hd : 2 - ‖ψ 0‖ ^ 2 ≠ 0 := by
    rw [← targetMass_eq_two_sub ψ hψ]
    exact (targetMass_pos ψ hψ).ne'
  have hdc : (2 : ℂ) - (‖ψ 0‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [errorDiagonal, errorOffDiagonal, Matrix.sub_apply, hb]
  all_goals field_simp [hdc]
  all_goals ring

private theorem errorOffDiagonal_norm_sq (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    ‖errorOffDiagonal ψ‖ ^ 2 =
      2 * ‖ψ 0‖ ^ 2 * (1 - ‖ψ 0‖ ^ 2) *
        (2 / 3 - (2 - ‖ψ 0‖ ^ 2)⁻¹) ^ 2 := by
  have hm := normalized_mass ψ hψ
  have hb : ‖ψ 1‖ ^ 2 = 1 - ‖ψ 0‖ ^ 2 := by linarith
  simp only [errorOffDiagonal, norm_mul, norm_star, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hb]
  ring

theorem explicit_channel_error_le (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    approximationError channel ψ ≤ (1 / 9 : ℝ) := by
  have hm := normalized_mass ψ hψ
  have ha0 : 0 ≤ ‖ψ 0‖ ^ 2 := sq_nonneg _
  have ha1 : ‖ψ 0‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖ψ 1‖]
  have hb := traceless_qubit_traceNorm_sq_le (errorDiagonal (‖ψ 0‖ ^ 2))
    (errorOffDiagonal ψ)
  rw [errorOffDiagonal_norm_sq ψ hψ] at hb
  have hs := scalar_error_sq_le (‖ψ 0‖ ^ 2) ha0 ha1
  change (8 * ‖ψ 0‖ ^ 2 / 9 - ‖ψ 0‖ ^ 2 / (2 - ‖ψ 0‖ ^ 2)) ^ 2 +
    2 * ‖ψ 0‖ ^ 2 * (1 - ‖ψ 0‖ ^ 2) *
      (2 / 3 - (2 - ‖ψ 0‖ ^ 2)⁻¹) ^ 2 ≤ _ at hs
  unfold approximationError
  rw [error_matrix ψ hψ]
  dsimp only [errorDiagonal] at hb ⊢
  have hn := Matrix.traceNorm_nonneg
    (!![((8 * ‖ψ 0‖ ^ 2 / 9 - ‖ψ 0‖ ^ 2 / (2 - ‖ψ 0‖ ^ 2) : ℝ) : ℂ),
          errorOffDiagonal ψ;
        star (errorOffDiagonal ψ),
          -((8 * ‖ψ 0‖ ^ 2 / 9 - ‖ψ 0‖ ^ 2 / (2 - ‖ψ 0‖ ^ 2) : ℝ) : ℂ)] : Operator 2)
  nlinarith

theorem explicit_channel_error_ket_zero :
    approximationError channel (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) = (1 / 9 : ℝ) := by
  let ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2) := Qatlib.Foundations.PureStateMath.Ket 0
  have hψ : Qatlib.Foundations.PureStateMath.Normalized ψ := normalized_ket 0
  have he : channel.map (outerProduct ψ) - targetDensity ψ =
      (!![(-1 / 9 : ℂ), 0; 0, (1 / 9 : ℂ)] : Operator 2) := by
    rw [error_matrix ψ hψ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ψ, ket_apply, errorDiagonal, errorOffDiagonal]
  have hh : (channel.map (outerProduct ψ) - targetDensity ψ).IsHermitian := by
    rw [he]
    change Matrix.conjTranspose _ = _
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]
  have ht : (channel.map (outerProduct ψ) - targetDensity ψ).trace = 0 := by
    rw [he]
    norm_num [Matrix.trace, Fin.sum_univ_two]
  have hl := abs_diagonal_re_le_half_traceNorm
    (channel.map (outerProduct ψ) - targetDensity ψ) hh ht (0 : Fin 2)
  have hl' : (1 / 9 : ℝ) ≤ approximationError channel ψ := by
    change _ ≤ approximationError channel ψ at hl
    rw [he] at hl
    norm_num at hl
    exact hl
  exact le_antisymm (explicit_channel_error_le ψ hψ) hl'

theorem explicit_channel_optimal_error : ExplicitChannelOptimalErrorSpecification := by
  exact ⟨explicit_channel_error_le,
    Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2), normalized_ket 0, explicit_channel_error_ket_zero⟩


end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit

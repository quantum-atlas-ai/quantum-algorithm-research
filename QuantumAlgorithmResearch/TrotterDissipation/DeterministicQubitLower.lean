module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitBasic
public import Qatlib.Concepts.MbqcFlow.FlowDecision.DiagonalTraceDistance
public import Mathlib.Tactic.Linarith
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# A sharp lower bound for deterministic single-copy approximation

The actual target is diag(1, sqrt 2). Three normalized inputs, positivity of
an arbitrary CPTP map, linearity and the diagonal trace-distance bound imply
that a uniform all-pure-input error must be at least 1/9. The output may be
mixed and need not satisfy any symmetry or branchwise correctness condition.

Source: an earlier research draft, commit 3f702397.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit

open Matrix
open scoped ComplexOrder

private def lowerPlus : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  ![(Real.sqrt 2 : ℂ) / 2, (Real.sqrt 2 : ℂ) / 2]

private def lowerMinus : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  ![(Real.sqrt 2 : ℂ) / 2, -((Real.sqrt 2 : ℂ) / 2)]

private theorem lower_amplitude_norm : ‖(Real.sqrt 2 : ℂ) / 2‖ ^ 2 = (1 / 2 : ℝ) := by
  norm_num [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow]

private theorem lowerPlus_normalized : Qatlib.Foundations.PureStateMath.Normalized lowerPlus := by
  change ∑ i : Fin 2, ‖lowerPlus i‖ ^ 2 = 1
  rw [Fin.sum_univ_two]
  change ‖(Real.sqrt 2 : ℂ) / 2‖ ^ 2 + ‖(Real.sqrt 2 : ℂ) / 2‖ ^ 2 = 1
  rw [lower_amplitude_norm]
  norm_num

private theorem lowerMinus_normalized : Qatlib.Foundations.PureStateMath.Normalized lowerMinus := by
  change ∑ i : Fin 2, ‖lowerMinus i‖ ^ 2 = 1
  rw [Fin.sum_univ_two]
  change ‖(Real.sqrt 2 : ℂ) / 2‖ ^ 2 + ‖-((Real.sqrt 2 : ℂ) / 2)‖ ^ 2 = 1
  rw [norm_neg, lower_amplitude_norm]
  norm_num

private theorem target_population_zero (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    (targetDensity ψ 0 0).re = (targetMass ψ)⁻¹ * ‖ψ 0‖ ^ 2 := by
  have hv : (targetMatrix *ᵥ ψ) 0 = ψ 0 := by
    simp [targetMatrix, Matrix.mulVec_diagonal]
  simp only [targetDensity, Matrix.smul_apply, smul_eq_mul, outerProduct_apply, hv,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem target_population_ket_zero :
    (targetDensity (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) 0 0).re = 1 := by
  rw [target_population_zero, targetMass_eq]
  norm_num [Qatlib.Foundations.PureStateMath.Ket]

private theorem target_population_plus : (targetDensity lowerPlus 0 0).re = (1 / 3 : ℝ) := by
  rw [target_population_zero, targetMass_eq]
  change (‖(Real.sqrt 2 : ℂ) / 2‖ ^ 2 + 2 * ‖(Real.sqrt 2 : ℂ) / 2‖ ^ 2)⁻¹ *
    ‖(Real.sqrt 2 : ℂ) / 2‖ ^ 2 = 1 / 3
  rw [lower_amplitude_norm]
  norm_num

private theorem target_population_minus : (targetDensity lowerMinus 0 0).re = (1 / 3 : ℝ) := by
  rw [target_population_zero, targetMass_eq]
  change (‖(Real.sqrt 2 : ℂ) / 2‖ ^ 2 + 2 * ‖-((Real.sqrt 2 : ℂ) / 2)‖ ^ 2)⁻¹ *
    ‖(Real.sqrt 2 : ℂ) / 2‖ ^ 2 = 1 / 3
  rw [norm_neg, lower_amplitude_norm]
  norm_num

private theorem pure_population_error_le (Φ : QuantumChannel 2 2)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    |(Φ.map (outerProduct ψ) 0 0).re - (targetDensity ψ 0 0).re| ≤
      approximationError Φ ψ := by
  have hρ := Φ.preservesDensity (isDensityOperator_outerProduct hψ)
  have hτ := targetDensity_isDensity ψ hψ
  have ht : (Φ.map (outerProduct ψ) - targetDensity ψ).trace = 0 := by
    rw [Matrix.trace_sub, hρ.2, hτ.2, sub_self]
  have h := abs_diagonal_re_le_half_traceNorm _ (hρ.1.isHermitian.sub hτ.1.isHermitian) ht
    (0 : Fin 2)
  simpa only [Matrix.sub_apply, Complex.sub_re, approximationError] using h

private theorem lower_input_sum :
    outerProduct lowerPlus + outerProduct lowerMinus =
      outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) + outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2)) := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.add_apply, outerProduct_apply, lowerPlus, lowerMinus, Qatlib.Foundations.PureStateMath.Ket,
      map_div, map_neg, Complex.conj_ofReal, map_ofNat, div_mul_div_comm, hs]

theorem deterministic_error_lower_bound : DeterministicLowerBoundSpecification := by
  intro Φ δ hbound
  have h0 := (pure_population_error_le Φ (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (normalized_ket _)).trans
    (hbound _ (normalized_ket _))
  have hp := (pure_population_error_le Φ lowerPlus lowerPlus_normalized).trans
    (hbound _ lowerPlus_normalized)
  have hm := (pure_population_error_le Φ lowerMinus lowerMinus_normalized).trans
    (hbound _ lowerMinus_normalized)
  rw [target_population_ket_zero] at h0
  rw [target_population_plus] at hp
  rw [target_population_minus] at hm
  have h1 : 0 ≤ (Φ.map (outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2))) 0 0).re := by
    have hρ := Φ.preservesDensity (isDensityOperator_outerProduct (normalized_ket (1 : Fin 2)))
    exact (RCLike.nonneg_iff.mp (hρ.1.diag_nonneg (i := (0 : Fin 2)))).1
  have hsum := congrArg (fun A : Operator 2 => (Φ.map A 0 0).re) lower_input_sum
  simp only [map_add, Matrix.add_apply, Complex.add_re] at hsum
  have h0lower := (abs_le.mp h0).1
  have hpupper := (abs_le.mp hp).2
  have hmupper := (abs_le.mp hm).2
  linarith


end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit

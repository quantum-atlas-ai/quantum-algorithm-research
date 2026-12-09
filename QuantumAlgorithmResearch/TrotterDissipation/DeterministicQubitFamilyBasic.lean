module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamilyModel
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

/-! # Actual target legality and population-error bridge for every κ ≥ 1 -/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily
open Matrix
open scoped ComplexOrder

theorem normalized_mass (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 :=
  DeterministicQubit.normalized_mass ψ hψ

theorem targetMass_eq (κ : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    targetMass κ ψ = ‖ψ 0‖ ^ 2 + κ ^ 2 * ‖ψ 1‖ ^ 2 := by
  simp [targetMass, targetMatrix, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
    Matrix.diagonal_apply, mul_pow, Complex.norm_real, Real.norm_eq_abs]

theorem targetMass_eq_parameter (κ : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    targetMass κ ψ = κ ^ 2 - (κ ^ 2 - 1) * ‖ψ 0‖ ^ 2 := by
  rw [targetMass_eq]
  have hb : ‖ψ 1‖ ^ 2 = 1 - ‖ψ 0‖ ^ 2 := by linarith [normalized_mass ψ hψ]
  rw [hb]
  ring

theorem targetMass_pos (κ : ℝ) (hκ : 1 ≤ κ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) : 0 < targetMass κ ψ := by
  rw [targetMass_eq]
  have hk2 : 0 ≤ κ ^ 2 - 1 := by nlinarith
  have hp := mul_nonneg hk2 (sq_nonneg ‖ψ 1‖)
  have hm := normalized_mass ψ hψ
  nlinarith

theorem targetDensity_isDensity (κ : ℝ) (hκ : 1 ≤ κ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) : IsDensityOperator (targetDensity κ ψ) := by
  have hp := targetMass_pos κ hκ ψ hψ
  have hi : (0 : ℂ) ≤ (targetMass κ ψ : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hp.le)
  refine ⟨(outerProduct_posSemidef _).smul hi, ?_⟩
  rw [targetDensity, Matrix.trace_smul, trace_outerProduct]
  change ((targetMass κ ψ)⁻¹ : ℂ) * (targetMass κ ψ : ℂ) = 1
  exact_mod_cast inv_mul_cancel₀ (ne_of_gt hp)

theorem target_population_zero (κ : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    (targetDensity κ ψ 0 0).re = (targetMass κ ψ)⁻¹ * ‖ψ 0‖ ^ 2 := by
  have hv : (targetMatrix κ *ᵥ ψ) 0 = ψ 0 := by
    simp [targetMatrix, Matrix.mulVec_diagonal]
  simp only [targetDensity, Matrix.smul_apply, smul_eq_mul, outerProduct_apply, hv,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem pure_population_error_le (κ : ℝ) (hκ : 1 ≤ κ) (Φ : QuantumChannel 2 2)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    |(Φ.map (outerProduct ψ) 0 0).re - (targetDensity κ ψ 0 0).re| ≤
      approximationError κ Φ ψ := by
  have hρ := Φ.preservesDensity (isDensityOperator_outerProduct hψ)
  have hτ := targetDensity_isDensity κ hκ ψ hψ
  have ht : (Φ.map (outerProduct ψ) - targetDensity κ ψ).trace = 0 := by
    rw [Matrix.trace_sub, hρ.2, hτ.2, sub_self]
  have h := abs_diagonal_re_le_half_traceNorm _ (hρ.1.isHermitian.sub hτ.1.isHermitian) ht
    (0 : Fin 2)
  simpa only [Matrix.sub_apply, Complex.sub_re, approximationError] using h

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily

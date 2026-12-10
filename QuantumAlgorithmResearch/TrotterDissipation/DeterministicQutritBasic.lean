module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutritScalarModel
public import Mathlib.Tactic.Linarith
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Actual target normalization and density legality for complex qutrit inputs. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit
open Matrix
open scoped ComplexOrder

theorem normalized_mass (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    ‖ψ 0‖^2+‖ψ 1‖^2+‖ψ 2‖^2 = 1 := by
  simpa [Qatlib.Foundations.PureStateMath.Normalized, Fin.sum_univ_succ, add_assoc] using hψ

theorem targetMass_eq (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) :
    targetMass ψ = ‖ψ 0‖^2+2*‖ψ 1‖^2+2*‖ψ 2‖^2 := by
  norm_num [targetMass, targetMatrix, Matrix.mulVec_diagonal, Fin.sum_univ_succ,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem targetMass_eq_two_sub (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    targetMass ψ = 2-‖ψ 0‖^2 := by
  rw [targetMass_eq]
  have hn := normalized_mass ψ hψ
  linarith

theorem targetMass_pos (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) : 0 < targetMass ψ := by
  rw [targetMass_eq_two_sub ψ hψ]
  have hn := normalized_mass ψ hψ
  nlinarith [sq_nonneg ‖ψ 1‖, sq_nonneg ‖ψ 2‖]

theorem targetDensity_isDensity (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    IsDensityOperator (targetDensity ψ) := by
  have hp := targetMass_pos ψ hψ
  have hi : (0 : ℂ) ≤ (targetMass ψ : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hp.le)
  refine ⟨(outerProduct_posSemidef _).smul hi, ?_⟩
  rw [targetDensity, Matrix.trace_smul, trace_outerProduct]
  change ((targetMass ψ)⁻¹ : ℂ)*(targetMass ψ : ℂ) = 1
  exact_mod_cast inv_mul_cancel₀ (ne_of_gt hp)

theorem worstInput_normalized (hcert : AlgebraicCertificate) : Qatlib.Foundations.PureStateMath.Normalized worstInput := by
  norm_num [Qatlib.Foundations.PureStateMath.Normalized, worstInput, Fin.sum_univ_succ, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hcert.source_pos.le,
    Real.sq_sqrt (sub_nonneg.mpr hcert.source_lt_one.le)]

theorem approximationError_nonneg (Φ : QuantumChannel 3 3) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) :
    0 ≤ approximationError Φ ψ :=
  mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)

theorem error_matrix_isHermitian (Φ : QuantumChannel 3 3)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    (Φ.map (outerProduct ψ)-targetDensity ψ).IsHermitian :=
  ((Φ.preservesDensity (isDensityOperator_outerProduct hψ)).1.isHermitian).sub
    (targetDensity_isDensity ψ hψ).1.isHermitian

theorem error_matrix_trace_zero (Φ : QuantumChannel 3 3)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    (Φ.map (outerProduct ψ)-targetDensity ψ).trace = 0 := by
  rw [Matrix.trace_sub, (Φ.preservesDensity (isDensityOperator_outerProduct hψ)).2,
    (targetDensity_isDensity ψ hψ).2, sub_self]

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit

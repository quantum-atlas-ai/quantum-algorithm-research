module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitModel
public import Mathlib.Tactic.Linarith
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

/-! # Legality of the actual normalized qubit target

These are representation lemmas for the frozen deterministic approximation
model. In particular, nonzero target mass is proved from normalization,
not requested as a caller-supplied certificate.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit
open Matrix
open scoped ComplexOrder

theorem normalized_mass (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by
  simpa only [Qatlib.Foundations.PureStateMath.Normalized, Fin.sum_univ_two] using hψ

theorem targetMass_eq (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    targetMass ψ = ‖ψ 0‖ ^ 2 + 2 * ‖ψ 1‖ ^ 2 := by
  simp [targetMass, targetMatrix, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
    Matrix.diagonal_apply, mul_pow, Complex.norm_real,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem targetMass_pos (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    0 < targetMass ψ := by
  rw [targetMass_eq]
  have hn := normalized_mass ψ hψ
  have hp := sq_nonneg ‖ψ 1‖
  linarith

theorem targetMass_eq_two_sub (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    targetMass ψ = 2 - ‖ψ 0‖ ^ 2 := by
  rw [targetMass_eq]
  have hn := normalized_mass ψ hψ
  linarith

theorem targetDensity_isDensity (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    IsDensityOperator (targetDensity ψ) := by
  have hp := targetMass_pos ψ hψ
  have hinv : (0 : ℂ) ≤ (targetMass ψ : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hp.le)
  refine ⟨(outerProduct_posSemidef _).smul hinv, ?_⟩
  rw [targetDensity, Matrix.trace_smul, trace_outerProduct]
  change ((targetMass ψ)⁻¹ : ℂ) * (targetMass ψ : ℂ) = 1
  exact_mod_cast inv_mul_cancel₀ (ne_of_gt hp)

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit

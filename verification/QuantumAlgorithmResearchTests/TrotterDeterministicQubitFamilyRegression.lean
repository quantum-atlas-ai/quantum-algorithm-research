import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamilyUpper
import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamilyLower
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Independent full G44/G45 types and actual complex-input family consumers. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.TrotterDeterministicQubitFamilyRegression
open Matrix QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily

example : ∀ (κ : ℝ) (hκ : 1 ≤ κ),
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ →
      approximationError κ (channel κ hκ) ψ ≤ sharpError κ) ∧
    (∃ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ ∧
      approximationError κ (channel κ hκ) ψ = sharpError κ) :=
  explicit_family_optimal_error

example : ∀ (κ : ℝ), 1 ≤ κ → ∀ (Φ : QuantumChannel 2 2) (δ : ℝ),
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ → approximationError κ Φ ψ ≤ δ) →
      sharpError κ ≤ δ := deterministic_family_error_lower_bound

example : ∀ (κ : ℝ), 1 ≤ κ → ∀ δ : ℝ,
    (∃ Φ : QuantumChannel 2 2, ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ →
      approximationError κ Φ ψ ≤ δ) ↔ sharpError κ ≤ δ := by
  intro κ hκ δ
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact deterministic_family_error_lower_bound κ hκ Φ δ hΦ
  · intro hδ
    exact ⟨channel κ hκ, fun ψ hψ => (explicit_family_error_le κ hκ ψ hψ).trans hδ⟩

-- The boundary κ=1 is part of both frozen types, with zero attainable error.
example : sharpError 1 = 0 := by simp [sharpError]

example : ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ →
    approximationError 1 (channel 1 (by norm_num)) ψ ≤ 0 := by
  intro ψ hψ
  simpa [sharpError] using explicit_family_error_le 1 (by norm_num) ψ hψ

example : approximationError 1 (channel 1 (by norm_num)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) = 0 := by
  simpa [sharpError] using explicit_family_error_ket_zero 1 (by norm_num)

example : sharpError (Real.sqrt 2) = (1 / 9 : ℝ) := by
  norm_num [sharpError, Real.sq_sqrt, Real.mul_self_sqrt]

example : approximationError 2 (channel 2 (by norm_num)) (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) =
    sharpError 2 := explicit_family_error_ket_zero 2 (by norm_num)

private def phaseInput : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  ![(Real.sqrt (1 / 2 : ℝ) : ℂ), Complex.I * (Real.sqrt (1 / 2 : ℝ) : ℂ)]

private theorem phaseInput_normalized : Qatlib.Foundations.PureStateMath.Normalized phaseInput := by
  norm_num [Qatlib.Foundations.PureStateMath.Normalized, phaseInput, Fin.sum_univ_two, norm_mul,
    Complex.norm_real, mul_pow, Real.sq_sqrt]

example : IsDensityOperator (targetDensity 2 phaseInput) :=
  targetDensity_isDensity 2 (by norm_num) phaseInput phaseInput_normalized

example : IsDensityOperator ((channel 2 (by norm_num)).map (outerProduct phaseInput)) :=
  (channel 2 (by norm_num)).preservesDensity (isDensityOperator_outerProduct phaseInput_normalized)

example : approximationError 2 (channel 2 (by norm_num)) phaseInput ≤ sharpError 2 :=
  explicit_family_error_le 2 (by norm_num) phaseInput phaseInput_normalized

end Qatlib.Tests.TrotterDeterministicQubitFamilyRegression

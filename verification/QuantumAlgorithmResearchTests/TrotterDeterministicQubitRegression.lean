import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitLower
import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitUpper
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
Independent expected types for the deterministic single-copy qubit model.
The target is its actual normalized matrix-vector image. These consumers
retain arbitrary complex amplitudes and require no positivity certificate
for target mass. Both complete frozen error endpoints are checked with their actual proofs.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.TrotterDeterministicQubitRegression
open Matrix QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit

example : ∑ j : Fin 2, (kraus j)ᴴ * kraus j = 1 := kraus_complete

example : ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2),
    targetMass ψ = ‖ψ 0‖ ^ 2 + 2 * ‖ψ 1‖ ^ 2 := targetMass_eq

example : ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ → 0 < targetMass ψ := targetMass_pos

example : ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ →
    IsDensityOperator (targetDensity ψ) := targetDensity_isDensity

-- Independent full G42: an all-complex-input guarantee and actual attainment.
example :
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ →
      approximationError channel ψ ≤ (1 / 9 : ℝ)) ∧
    (∃ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ ∧
      approximationError channel ψ = (1 / 9 : ℝ)) :=
  explicit_channel_optimal_error

example : approximationError channel (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) = (1 / 9 : ℝ) :=
  explicit_channel_error_ket_zero

-- The full frozen lower endpoint retains arbitrary channels and real δ.
example : ∀ (Φ : QuantumChannel 2 2) (δ : ℝ),
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ → approximationError Φ ψ ≤ δ) →
    (1 / 9 : ℝ) ≤ δ := deterministic_error_lower_bound

-- Neither a success flag nor a purity premise can hide an exact deterministic
-- implementation of this nonunitary target.
example : ¬ ∃ Φ : QuantumChannel 2 2,
    ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ → approximationError Φ ψ = 0 := by
  rintro ⟨Φ, hΦ⟩
  have h := deterministic_error_lower_bound Φ 0 (fun ψ hψ => (hΦ ψ hψ).le)
  norm_num at h

example : ¬ ∃ Φ : QuantumChannel 2 2,
    ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ → approximationError Φ ψ ≤ (1 / 10 : ℝ) := by
  rintro ⟨Φ, hΦ⟩
  have h := deterministic_error_lower_bound Φ (1 / 10) hΦ
  norm_num at h

-- A non-real relative phase is retained by the actual target, rather than
-- replaced by a diagonal state. This input has mass 3/2 and nonzero coherence.
private def phaseInput : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  ![(Real.sqrt (1 / 2 : ℝ) : ℂ), Complex.I * (Real.sqrt (1 / 2 : ℝ) : ℂ)]

private theorem phaseInput_normalized : Qatlib.Foundations.PureStateMath.Normalized phaseInput := by
  norm_num [Qatlib.Foundations.PureStateMath.Normalized, phaseInput, Fin.sum_univ_two, norm_mul,
    Complex.norm_real, mul_pow, Real.sq_sqrt]

example : targetMass phaseInput = 3 / 2 := by
  rw [targetMass_eq]
  norm_num [phaseInput, norm_mul, Complex.norm_real, mul_pow, Real.sq_sqrt]

example : IsDensityOperator (targetDensity phaseInput) :=
  targetDensity_isDensity phaseInput phaseInput_normalized

example : approximationError channel phaseInput ≤ (1 / 9 : ℝ) :=
  explicit_channel_error_le phaseInput phaseInput_normalized

-- Combining the actual channel and arbitrary-channel obstruction gives the
-- threshold without restricting the competing channel's output purity.
example : ∀ δ : ℝ,
    (∃ Φ : QuantumChannel 2 2, ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2), Qatlib.Foundations.PureStateMath.Normalized ψ →
      approximationError Φ ψ ≤ δ) ↔ (1 / 9 : ℝ) ≤ δ := by
  intro δ
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact deterministic_error_lower_bound Φ δ hΦ
  · intro hδ
    exact ⟨channel, fun ψ hψ => (explicit_channel_error_le ψ hψ).trans hδ⟩

-- The unnormalized zero vector is not accidentally admitted as a unit input.
example : ¬ Qatlib.Foundations.PureStateMath.Normalized (0 : Qatlib.Foundations.PureStateMath.QState (Fin 2)) := by
  simp [Qatlib.Foundations.PureStateMath.Normalized]

end Qatlib.Tests.TrotterDeterministicQubitRegression

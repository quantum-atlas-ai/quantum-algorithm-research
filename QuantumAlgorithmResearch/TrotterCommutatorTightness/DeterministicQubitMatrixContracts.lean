import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrixModel
open Qatlib.Concepts.AdaptiveCP.BranchTrace Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
/-! Independent full G46/G47 contracts. No normal form is an input premise. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrix.Contracts
open Matrix
open DeterministicQubitFamily (sharpError)
open QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrix

def G46 : Prop :=
  ∀ (M : Operator 2), IsUnit M →
    1 ≤ euclideanConditionNumber M ∧
      ∃ (s : ℝ) (U V : Matrix.unitaryGroup (Fin 2) ℂ),
        0 < s ∧ M = (s : ℂ) •
          (U.val * DeterministicQubitFamily.targetMatrix (euclideanConditionNumber M) * V.valᴴ)

def G47 : Prop :=
  (∀ (M : Operator 2), IsUnit M → ∀ (δ : ℝ),
    (∃ Φ : QuantumChannel 2 2,
      ∀ ψ : QState (Fin 2), Normalized ψ → errorForMatrix M Φ ψ ≤ δ) ↔
      sharpError (euclideanConditionNumber M) ≤ δ) ∧
  (∀ (M : Operator 2), IsUnit M →
    ∃ Φ : QuantumChannel 2 2,
      (∀ ψ : QState (Fin 2), Normalized ψ →
        errorForMatrix M Φ ψ ≤ sharpError (euclideanConditionNumber M)) ∧
      (∃ ψ : QState (Fin 2), Normalized ψ ∧
        errorForMatrix M Φ ψ = sharpError (euclideanConditionNumber M)))

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitMatrix.Contracts

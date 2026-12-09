import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamilyModel
open Qatlib.Concepts.AdaptiveCP.BranchTrace Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
/-! Canonical independent full contracts for `G44` and `G45`.
The case κ=1 is included. Inputs and competing CPTP channels have no
symmetry, purity-of-output, Kraus, or error-certificate restrictions. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily.Contracts
open QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily

def G44 : Prop :=
  ∀ (κ : ℝ) (hκ : 1 ≤ κ),
    (∀ ψ : QState (Fin 2), Normalized ψ →
      approximationError κ (channel κ hκ) ψ ≤ sharpError κ) ∧
    (∃ ψ : QState (Fin 2), Normalized ψ ∧
      approximationError κ (channel κ hκ) ψ = sharpError κ)

def G45 : Prop :=
  ∀ (κ : ℝ), 1 ≤ κ → ∀ (Φ : QuantumChannel 2 2) (δ : ℝ),
    (∀ ψ : QState (Fin 2), Normalized ψ → approximationError κ Φ ψ ≤ δ) →
      sharpError κ ≤ δ

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily.Contracts

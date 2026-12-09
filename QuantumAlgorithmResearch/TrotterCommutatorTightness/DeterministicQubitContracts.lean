import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitModel
open Qatlib.Concepts.AdaptiveCP.BranchTrace Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
/-!
Canonical independent contracts for `G42` and `G43`.
Both range over arbitrary normalized complex qubit inputs. G43 allows every
CPTP qubit channel, without imposing the construction's Kraus representation.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit.Contracts
open QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit

def G42 : Prop :=
  (∀ ψ : QState (Fin 2), Normalized ψ →
    approximationError channel ψ ≤ (1 / 9 : ℝ)) ∧
  (∃ ψ : QState (Fin 2), Normalized ψ ∧
    approximationError channel ψ = (1 / 9 : ℝ))

def G43 : Prop :=
  ∀ (Φ : QuantumChannel 2 2) (δ : ℝ),
    (∀ ψ : QState (Fin 2), Normalized ψ → approximationError Φ ψ ≤ δ) →
    (1 / 9 : ℝ) ≤ δ

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubit.Contracts

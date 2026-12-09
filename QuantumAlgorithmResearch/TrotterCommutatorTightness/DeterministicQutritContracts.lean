import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutritModel
open Qatlib.Concepts.AdaptiveCP.BranchTrace Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
/-! Independent complete types for G48/G49. The algebraic root and the actual
three-Kraus CPTP are constructed inside the model, with no supplied certificate.
All normalized complex inputs and all competing CPTP channels are retained. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit.Contracts
open QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit

def G48 : Prop :=
  (∀ ψ : QState (Fin 3), Normalized ψ → approximationError channel ψ ≤ sharpError) ∧
  Normalized worstInput ∧ approximationError channel worstInput = sharpError ∧
  (1397/10000 : ℝ) < sharpError ∧ sharpError < (699/5000 : ℝ)

def G49 : Prop :=
  ∀ (Φ : QuantumChannel 3 3) (δ : ℝ),
    (∀ ψ : QState (Fin 3), Normalized ψ → approximationError Φ ψ ≤ δ) → sharpError ≤ δ

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit.Contracts

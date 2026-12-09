import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralWeightedChannel
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring

/-! Complete-type consumers of the same general stationary-ratio channel. -/
set_option autoImplicit false
set_option warningAsError true

namespace Tests.CouplingCPGeneralChannel

open QuantumAlgorithmResearch.CouplingCPCharacterization.General

open scoped BigOperators ComplexOrder

example :
    ∀ (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S),
      (CompletelyPositive (weightedMap S π) ↔ (reshuffled S).PosSemidef) ∧
      TracePreserving (weightedMap S π) ∧
      IsPureDensityOperator (sourceTarget π) ∧
      weightedLift S π (sourceTarget π) = sourceTarget π :=
  general_channel_endpoint

-- Input-output index order, actual square roots, and the original C, not a
-- freely supplied Choi certificate or Kraus family.
example (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (a b x y : Fin n) :
    ChoiMatrix (weightedMap S π) (a, x) (b, y) =
      (((Real.sqrt (π.prob x) : ℂ) * (Real.sqrt (π.prob y) : ℂ)) /
        ((Real.sqrt (π.prob a) : ℂ) * (Real.sqrt (π.prob b) : ℂ))) *
          (S.coupling a b x y : ℂ) :=
  weightedMap_choi_entry S π (a, x) (b, y)

-- Trace preservation is for every complex matrix, including off-diagonal and
-- non-Hermitian inputs. No CP premise is needed.
example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    Matrix.trace (weightedLift S π A) = Matrix.trace A :=
  weightedLift_trace π A

example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) :
    (sourceTarget π).PosSemidef ∧ Matrix.trace (sourceTarget π) = 1 ∧
      sourceTarget π * sourceTarget π = sourceTarget π ∧
      weightedLift S π (sourceTarget π) = sourceTarget π :=
  ⟨sourceTarget_posSemidef π, sourceTarget_trace π, sourceTarget_idempotent π,
    weightedLift_target π⟩

#print axioms general_channel_endpoint
#print axioms weightedMap_completelyPositive_iff
#print axioms weightedLift_target

end Tests.CouplingCPGeneralChannel

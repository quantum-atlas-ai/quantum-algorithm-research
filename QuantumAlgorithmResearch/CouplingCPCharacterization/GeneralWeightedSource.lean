import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSource
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# The original stationary-ratio lift of a general coupling

Stationarity and positive probabilities are classical input data. Neither CP,
trace preservation nor a quantum fixed point is a field of the model. All
matrix entries use the original coupling, not a newly chosen Kraus map.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open scoped BigOperators ComplexOrder

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A positive normalized stationary law of the same one-copy kernel. -/
structure StationaryLaw (S : CouplingSource Ω) where
  prob : Ω → ℝ
  positive : ∀ x, 0 < prob x
  normalized : ∑ x, prob x = 1
  stationary : ∀ a, ∑ x, S.kernel a x * prob x = prob a

noncomputable def sourceAmplitude {S : CouplingSource Ω} (π : StationaryLaw S)
    (x : Ω) : ℂ := (Real.sqrt (π.prob x) : ℂ)

/-- The actual square-root qsample projector. -/
noncomputable def sourceTarget {S : CouplingSource Ω} (π : StationaryLaw S) :
    Matrix Ω Ω ℂ := fun x y => sourceAmplitude π x * star (sourceAmplitude π y)

/-- The literal Definition-6 stationary-ratio formula on all complex matrices. -/
noncomputable def weightedLift (S : CouplingSource Ω) (π : StationaryLaw S)
    (A : Matrix Ω Ω ℂ) : Matrix Ω Ω ℂ :=
  fun x y => ∑ a, ∑ b,
    ((sourceAmplitude π x * sourceAmplitude π y) /
      (sourceAmplitude π a * sourceAmplitude π b)) * (S.coupling a b x y : ℂ) * A a b

noncomputable def weightedMap (S : CouplingSource Ω) (π : StationaryLaw S) :
    Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ where
  toFun := weightedLift S π
  map_add' := by
    intro A B
    ext x y
    simp [weightedLift, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro z A
    ext x y
    simp [weightedLift, Finset.mul_sum, mul_left_comm]

/-- The unweighted, reshuffled source array, in input-output index order. -/
noncomputable def reshuffled (S : CouplingSource Ω) : Matrix (Ω × Ω) (Ω × Ω) ℂ :=
  fun i j => (S.coupling i.1 j.1 i.2 j.2 : ℂ)

noncomputable def choiWeight {S : CouplingSource Ω} (π : StationaryLaw S)
    (i : Ω × Ω) : ℂ := sourceAmplitude π i.2 / sourceAmplitude π i.1

/-- The complete first channel bridge, before the separate PURE criterion. -/
def GeneralChannelEndpoint : Prop :=
  ∀ (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    (CompletelyPositive (weightedMap S π) ↔ (reshuffled S).PosSemidef) ∧
    TracePreserving (weightedMap S π) ∧
    IsPureDensityOperator (sourceTarget π) ∧
    weightedLift S π (sourceTarget π) = sourceTarget π

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

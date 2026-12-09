import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPhaseCharacters
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Original-source CP and unique pure qsample; actual integer lattice. -/
set_option autoImplicit false
set_option warningAsError true

namespace Tests.CouplingCPGeneralClassification
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open scoped ComplexOrder

example (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hi : Irreducible S) (o : Fin n) :
    (CompletelyPositive (weightedMap S π) ∧
      ∀ A, IsPureDensityOperator A → weightedLift S π A = A → A = sourceTarget π) ↔
        (reshuffled S).PosSemidef ∧ phaseLattice S o = ⊤ :=
  general_cp_unique_pure_iff n S π hi o

-- Full pure-state classification, not just characters assumed as input.
example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (hi : Irreducible S) (o : Ω)
    (A : Matrix Ω Ω ℂ) :
    (A.PosSemidef ∧ Matrix.trace A = 1 ∧ A * A = A ∧ weightedLift S π A = A) ↔
      ∃ χ : AddChar (rootLattice Ω ⧸ phaseLattice S o) Circle,
        A = fun x y =>
          ((Real.sqrt (π.prob x) : ℂ) * (χ (phaseLabel S o x) : ℂ)) *
            star ((Real.sqrt (π.prob y) : ℂ) * (χ (phaseLabel S o y) : ℂ)) :=
  pure_fixed_iff_character π hi o A

-- The character parametrization has no duplicate projectors from global phase.
example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (hi : Irreducible S) (o : Ω) :
    Function.Injective (characterProjector π (o := o)) :=
  characterProjector_injective π hi o

-- These two properties are consequences for the very same map, not extra
-- hypotheses on the classifier. Pure uniqueness alone makes no convergence claim.
example (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S) :
    TracePreserving (weightedMap S π) ∧ IsPureDensityOperator (sourceTarget π) ∧
      weightedLift S π (sourceTarget π) = sourceTarget π :=
  (general_channel_endpoint n S π).2

#print axioms general_cp_unique_pure_iff
#print axioms pure_fixed_iff_character
#print axioms characterProjector_injective

end Tests.CouplingCPGeneralClassification

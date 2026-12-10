import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPureFixed
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! All fixed pure densities, without an assumed vector or CP premise. -/
set_option autoImplicit false
set_option warningAsError true

namespace Tests.CouplingCPGeneralPure
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open scoped BigOperators ComplexOrder

example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (hi : Irreducible S)
    (A : Matrix Ω Ω ℂ) (hA : weightedLift S π A = A) :
    ∀ x, A x x = (π.prob x : ℂ) * Matrix.trace A :=
  weightedLift_fixed_diagonal π hi A hA

-- This consumes the standard pure-density predicate and the literal source lift.
example (n : ℕ) (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hi : Irreducible S) (A : Matrix (Fin n) (Fin n) ℂ) :
    (IsPureDensityOperator A ∧ weightedLift S π A = A) ↔
      ∃ z : Fin n → ℂ, (∀ x, Complex.normSq (z x) = 1) ∧
        A = (fun x y => ((Real.sqrt (π.prob x) : ℂ) * z x) *
          star ((Real.sqrt (π.prob y) : ℂ) * z y)) ∧
        ∀ a b x y, 0 < S.coupling a b x y →
          z a * star (z b) = z x * star (z y) := by
  dsimp only [IsPureDensityOperator, IsDensityOperator, UnitPhases,
    phaseProjector, sourceAmplitude, phaseCoherence]
  simp only [and_assoc]
  exact pure_fixed_iff_phase_support π hi A

#print axioms pure_fixed_iff_phase_support
#print axioms pure_density_vector
#print axioms phaseProjector_fixed_iff

end Tests.CouplingCPGeneralPure

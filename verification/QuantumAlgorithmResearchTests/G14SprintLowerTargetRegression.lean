module

import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerTarget
import Qatlib.Concepts.GateVocabulary.GateVocab.GateVocabularyDefs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict lower-bound consumer for a noncommuting physical propagator -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.G14SprintLowerTargetRegression

open scoped ComplexOrder Matrix.Norms.L2Operator
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

/-- One data qubit and one spectator qubit. -/
private def layout : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-- The rational physical case `a=1, ω=2, t=1, ε=ζ=1/4` is passed through literal
unitary queries on two qubits. The consumer supplies the measured conditional-state
contract and expected budget, with no distinguishability or prefix premise. -/
theorem rational_elliptic_adaptive_lower {R : ℕ}
    (S : ℝ → Fin R) (P : Program 4 R) (ρ : Operator 4) (hρ : ρ.PosSemidef)
    (htrace : (Matrix.trace ρ).re = 1) (accepted : Path P → Bool) (Q : ℝ)
    (hcorrect : ∀ (U : Operator 2) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ),
      G14AcceptedCorrect
        (g14AcceptedData layout (prepQueryChannel (g14WorkspaceLift layout U)
          (g14WorkspaceLift_unitary layout U hU)) S P ρ accepted)
        (g14TargetDensity (g14ExactPropagator ((2 : ℂ) • pauliFin 1) (1 - pauliFin 3) 1) U 0)
        (1 - 1 / 4) (1 / 4))
    (hbudget : ∀ (U : Operator 2) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ),
      prepProtocolQueries (prepQueryChannel (g14WorkspaceLift layout U)
        (g14WorkspaceLift_unitary layout U hU)) S P ρ ≤ Q) :
    (81 / 2048 : ℝ) * g14Condition (g14ExactPropagator ((2 : ℂ) • pauliFin 1) (1 - pauliFin 3) 1)
      ≤ Q := by
  have h := g14PropagatorExpectedLower ((2 : ℂ) • pauliFin 1) (1 - pauliFin 3) 1 0
    layout S P ρ hρ htrace accepted
    (ζ := 1 / 4) (ε := 1 / 4) (by norm_num) (by norm_num) hcorrect hbudget
  convert h using 1
  ring

end QuantumAlgorithmResearchTests.G14SprintLowerTargetRegression

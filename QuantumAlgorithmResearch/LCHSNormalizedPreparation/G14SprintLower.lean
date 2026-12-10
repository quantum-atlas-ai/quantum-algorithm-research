module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerExpected

/-! # Physical adaptive preparation-query lower bound for G14 -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

open scoped ComplexOrder ENNReal
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol

/-- The exact physical G14 exponential lower-bounds the worst-case expected cost
under ordinary forward and inverse state preparation access. -/
theorem g14PropagatorWorstQueries_lower {n a d R : ℕ} [Nontrivial (Fin n)]
    (H L : Operator n) (t : ℝ) (source : Fin n)
    (layout : Fin n × Fin a ≃ Fin d)
    (S : ℝ → Fin R) (code : ℕ → PrepMachineStep d R) (pc : ℕ) (ρ : Operator d)
    (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    {ζ ε : ℝ} (hζ : ζ < 1) (hε : ε < 1)
    (hcorrect : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ),
      G14AcceptedCorrect
        (g14MachineAcceptedData layout code pc (prepQueryChannel (g14WorkspaceLift layout U)
          (g14WorkspaceLift_unitary layout U hU)) S ρ)
        (g14TargetDensity (g14ExactPropagator H L t) U source) (1-ζ) ε) :
    ENNReal.ofReal (((1-ζ) * (1-ε)) ^ 2 * g14Condition (g14ExactPropagator H L t) / 8) ≤
      g14MachineWorstQueries (g14WorkspaceLift layout) (g14WorkspaceLift_unitary layout)
        S code pc ρ :=
  g14MachineWorstQueries_lower _ (g14ExactPropagator_isUnit H L t) source layout
    (g14WorkspaceLift layout) (g14WorkspaceLift_unitary layout) (g14WorkspaceLift_distance layout)
    S code pc ρ hρ htrace (sub_pos.mpr hζ) hε hcorrect

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

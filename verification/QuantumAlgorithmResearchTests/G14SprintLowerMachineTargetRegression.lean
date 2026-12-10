module

import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower
import Qatlib.Concepts.GateVocabulary.GateVocab.GateVocabularyDefs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict test of the physical lower bound through arbitrary stopping times -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.G14SprintLowerMachineTargetRegression

open scoped ComplexOrder Matrix.Norms.L2Operator ENNReal
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

/-- The original one-qubit problem is embedded into a one-qubit ancillary workspace. -/
private def layout : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-- Pin the sign of the Hamiltonian in the paper's physical evolution. -/
private theorem exact_propagator_matches_paper (H L : Operator 2) (t : ℝ) :
    g14ExactPropagator H L t = NormedSpace.exp ((t : ℂ) • (Complex.I • H - L)) := rfl

/-- A rational Pauli fixture exercises the controller theorem with no bound on its
halting time. The conclusion applies directly to the worst expected query cost of
its full legal completions. -/
theorem rational_elliptic_unbounded_lower {R : ℕ}
    (S : ℝ → Fin R) (code : ℕ → PrepMachineStep 4 R) (pc : ℕ)
    (ρ : Operator 4) (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    (hcorrect : ∀ (U : Operator 2) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ),
      G14AcceptedCorrect
        (g14MachineAcceptedData layout code pc (prepQueryChannel (g14WorkspaceLift layout U)
          (g14WorkspaceLift_unitary layout U hU)) S ρ)
        (g14TargetDensity (g14ExactPropagator ((2 : ℂ) • pauliFin 1) (1 - pauliFin 3) 1) U 0)
        (1 - 1 / 4) (1 / 4)) :
    ENNReal.ofReal ((81 / 2048 : ℝ) *
      g14Condition (g14ExactPropagator ((2 : ℂ) • pauliFin 1) (1 - pauliFin 3) 1)) ≤
      g14MachineWorstQueries (g14WorkspaceLift layout) (g14WorkspaceLift_unitary layout)
        S code pc ρ := by
  have h := g14PropagatorWorstQueries_lower ((2 : ℂ) • pauliFin 1) (1 - pauliFin 3) 1 0
    layout S code pc ρ hρ htrace
    (ζ := 1 / 4) (ε := 1 / 4) (by norm_num) (by norm_num) hcorrect
  have hscale : ((1 - (1 / 4 : ℝ)) * (1 - 1 / 4)) ^ 2 *
      g14Condition (g14ExactPropagator ((2 : ℂ) • pauliFin 1) (1 - pauliFin 3) 1) / 8 =
      (81 / 2048 : ℝ) * g14Condition (g14ExactPropagator ((2 : ℂ) • pauliFin 1) (1 - pauliFin 3) 1) := by
    ring
  rwa [hscale] at h

/-- One data qubit, one ancillary qubit, and a three-sector coherent mode register. -/
private def coherentLayout : (Fin 2 × Fin 2) × Fin 3 ≃ Fin 12 :=
  (Equiv.prodCongr layout (Equiv.refl _)).trans finProdFinEquiv

/-- The same physical fixture and conditional cost bound survive the stronger coherent
identity/forward/inverse access, with no change to the actual terminal contract. -/
theorem rational_elliptic_coherent_lower {R : ℕ}
    (S : ℝ → Fin R) (code : ℕ → PrepMachineStep 12 R) (pc : ℕ)
    (ρ : Operator 12) (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1) (Q : ℝ)
    (hcorrect : ∀ (U : Operator 2) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ),
      G14AcceptedCorrect
        (g14MachineAcceptedData (g14ThreeWayLayout coherentLayout) code pc
          (prepQueryChannel (g14ThreeWayAccess coherentLayout U)
            (g14ThreeWayAccess_unitary coherentLayout U hU)) S ρ)
        (g14TargetDensity (g14ExactPropagator ((2 : ℂ) • pauliFin 1) (1 - pauliFin 3) 1) U 0)
        (1 - 1 / 4) (1 / 4))
    (hbudget : ∀ (U : Operator 2) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (k : ℕ),
      machinePrefixQueries code pc k (prepQueryChannel (g14ThreeWayAccess coherentLayout U)
        (g14ThreeWayAccess_unitary coherentLayout U hU)) S ρ ≤ Q) :
    (81 / 2048 : ℝ) * g14Condition (g14ExactPropagator ((2 : ℂ) • pauliFin 1) (1 - pauliFin 3) 1)
      ≤ Q := by
  have h := g14PropagatorThreeWayExpectedLower ((2 : ℂ) • pauliFin 1) (1 - pauliFin 3) 1 0
    coherentLayout S code pc ρ hρ htrace
    (ζ := 1 / 4) (ε := 1 / 4) (by norm_num) (by norm_num) hcorrect hbudget
  convert h using 1
  ring

end QuantumAlgorithmResearchTests.G14SprintLowerMachineTargetRegression

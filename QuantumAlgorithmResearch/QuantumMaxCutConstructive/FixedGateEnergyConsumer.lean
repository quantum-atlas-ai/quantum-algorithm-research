import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteSamplingEnergy
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit

/-!
# Finite-bit expected energy of actual fixed words

This consumer instantiates the finite-sampling theorem with the state obtained
by running each concrete fixed-gate word from the all-zero ket. Positivity and
trace one are derived, not assumed. The coupling and conditional local loss
remain implementation obligations; word generation and its polynomial bit
cost are not implied by this conditional energy theorem.
-/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState MatchingAugmentedSDP StarBoundsAndGramRounding
open EndToEndQuantumApproximation GeneralGraphStateRounding MatchingRelaxationRounding
open FixedGateExecution FiniteSamplingEnergy

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateEnergyConsumer

theorem fixed_words_r05_expected_energy
    {n : ℕ} {E Ω : Type*} [DecidableEq E] [Fintype E] [MeasurableSpace Ω]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (C : Matrix (Fin n) (Fin n) ℝ) (x : E → ℝ)
    (h : MatchingRelaxationFeasible src dst C x)
    (b a : ℕ)
    (program : (Fin b → Bool) → (Fin a → Bool) → List (LocalGate n))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin 3 → EuclideanSpace ℝ (Fin n)) (seed : Ω → Fin b → Bool)
    (hZ : MeasurePreserving Z μ (threeRowLaw (Fin n)))
    (hseed : MeasurePreserving seed μ (PMF.uniformOfFintype' (Fin b → Bool)).toMeasure)
    (good : Set Ω) (hgood : MeasurableSet good)
    (β : ℝ) (hβ : 0 ≤ β) (hprob : μ.real goodᶜ ≤ (37 / 500 : ℝ) * β)
    (ε_out : ℝ) (hε_out : 0 ≤ ε_out)
    (hlocal : ∀ ω ∈ good,
      sampleQuantumHybridEnergy w src dst (graphMatchingCandidate src dst)
          (emptyGraphMatchingIndex src dst) (relaxationGramVec C) (Z ω) -
        ((176 / 15625 : ℝ) * β + ε_out) * (∑ e : E, w e) ≤
      (Matrix.trace (globalGraphHamiltonian w src dst *
        fairBitAverageDensity a (fun t => executeDensity (program (seed ω) t)))).re) :
    (∀ s t, (executeDensity (program s t)).PosSemidef ∧
      Matrix.trace (executeDensity (program s t)) = 1 ∧
      QueryCount (fixedCircuit (program s t)) = 0 ∧
      GateCount (fixedCircuit (program s t)) = (program s t).length) ∧
    idealRatio * matchingRelaxationObjective w src dst C -
        ((5329 / 62500 : ℝ) * β + ε_out) * (∑ e : E, w e) ≤
      (2 ^ (b + a) : ℝ)⁻¹ *
        ∑ st : (Fin b → Bool) × (Fin a → Bool),
          (Matrix.trace (globalGraphHamiltonian w src dst *
            executeDensity (program st.1 st.2))).re := by
  refine ⟨fun s t => seededExecution_physical_and_counts (program s) t, ?_⟩
  exact fair_bits_r05_joint_output_energy w hw src dst hne hsimple C x h b a
    (fun s t => executeDensity (program s t))
    (fun s t => (executeDensity_physical (program s t)).1)
    (fun s t => (executeDensity_physical (program s t)).2)
    μ Z seed hZ hseed good hgood β hβ hprob ε_out hε_out hlocal

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateEnergyConsumer

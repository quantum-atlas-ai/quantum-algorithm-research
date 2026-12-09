import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.SeedDependentTwoPointConfidence
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false

namespace Qatlib.Tests.SeedDependentTwoPointConfidenceRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

-- Complete literal type, including seed-dependent inputs and first-oracle cost.
example {D r : ℕ} (p : FinDist (Fin r))
    (P : Fin r → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Fin r → Operator D) (hrho : ∀ j, IsDensityOperator (rho j))
    (decode : Fin r → List (ℕ × ℕ) → ℝ) (a b epsilon confidence : ℝ)
    (hsep : 2*epsilon < b-a)
    (hsuccessU : confidence ≤ ∑ j, p.prob j * mixedObservedEventMass U (P j) (rho j)
      (fun _ rec => decide (|decode j rec-a| ≤ epsilon)))
    (hsuccessV : confidence ≤ ∑ j, p.prob j * mixedObservedEventMass V (P j) (rho j)
      (fun _ rec => decide (|decode j rec-b| ≤ epsilon))) :
    2*confidence-1 ≤ ‖U-V‖ * ∑ j, p.prob j * mixedExpectedQueries U (P j) (rho j) :=
  seed_dependent_two_point_confidence_lower p P hP U V hU hV rho hrho decode
    a b epsilon confidence hsep hsuccessU hsuccessV

noncomputable def halfSeed : FinDist (Fin 2) where
  prob _ := 1/2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

def haltProgram (_ : Fin 2) : ObservedCircuit (Fin 1) := .halt false

def seedDecode (j : Fin 2) (_ : List (ℕ × ℕ)) : ℝ := j.val

lemma scalar_density : IsDensityOperator (1 : Operator 1) := by
  constructor
  · exact Matrix.PosSemidef.one
  · norm_num [Matrix.trace]

lemma zero_target_success :
    (∑ j, halfSeed.prob j * mixedObservedEventMass (1 : Operator 1) (haltProgram j) 1
      (fun _ rec => decide (|seedDecode j rec-0| ≤ 0))) = 1/2 := by
  norm_num [halfSeed, haltProgram, seedDecode, mixedObservedEventMass,
    observedMixedTraces, mixedMass, Matrix.trace, Fin.sum_univ_two]

lemma one_target_success :
    (∑ j, halfSeed.prob j * mixedObservedEventMass (1 : Operator 1) (haltProgram j) 1
      (fun _ rec => decide (|seedDecode j rec-1| ≤ 0))) = 1/2 := by
  norm_num [halfSeed, haltProgram, seedDecode, mixedObservedEventMass,
    observedMixedTraces, mixedMass, Matrix.trace, Fin.sum_univ_two]

lemma zero_queries :
    (∑ j, halfSeed.prob j * mixedExpectedQueries (1 : Operator 1) (haltProgram j) 1) = 0 := by
  simp [haltProgram, mixedExpectedQueries, observedMixedTraces]

-- The confidence threshold 1/2 is tight: the same zero-query randomized
-- algorithm succeeds at both separated targets with exactly that probability.
example :
    (2*(1/2)-1 : ℝ) ≤ ‖(1 : Operator 1)-1‖ *
      ∑ j, halfSeed.prob j * mixedExpectedQueries (1 : Operator 1) (haltProgram j) 1 := by
  exact seed_dependent_two_point_confidence_lower halfSeed haltProgram (fun _ => trivial)
    1 1 (Matrix.unitaryGroup (Fin 1) ℂ).one_mem (Matrix.unitaryGroup (Fin 1) ℂ).one_mem
    (fun _ => 1) (fun _ => scalar_density) seedDecode 0 1 0 (1/2)
    (by norm_num) (by rw [zero_target_success]) (by rw [one_target_success])

example :
    (2*(1/2)-1 : ℝ) = ‖(1 : Operator 1)-1‖ *
      ∑ j, halfSeed.prob j * mixedExpectedQueries (1 : Operator 1) (haltProgram j) 1 := by
  rw [zero_queries]
  norm_num

-- Confidence above one half is impossible for the same zero-query experiment.
example (c : ℝ) (hc : 1/2 < c)
    (hzero : c ≤ ∑ j, halfSeed.prob j * mixedObservedEventMass (1 : Operator 1)
      (haltProgram j) 1 (fun _ rec => decide (|seedDecode j rec-0| ≤ 0)))
    (hone : c ≤ ∑ j, halfSeed.prob j * mixedObservedEventMass (1 : Operator 1)
      (haltProgram j) 1 (fun _ rec => decide (|seedDecode j rec-1| ≤ 0))) : False := by
  have h := seed_dependent_two_point_confidence_lower halfSeed haltProgram (fun _ => trivial)
    1 1 (Matrix.unitaryGroup (Fin 1) ℂ).one_mem (Matrix.unitaryGroup (Fin 1) ℂ).one_mem
    (fun _ => 1) (fun _ => scalar_density) seedDecode 0 1 0 c (by norm_num) hzero hone
  rw [zero_queries] at h
  linarith

end Qatlib.Tests.SeedDependentTwoPointConfidenceRegression

import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.AmplitudeExpectedHybrid
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeAdaptiveLower
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Two-point lower bounds for actual expected queries

Expected cost is the full randomized instrument's mass-weighted leaf count.
The same seed, adaptive trees, input, and decoder serve both oracles. Neither
postselection nor a syntactic worst-case cap is used in the lower bound.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- Actual expected query cost, including all seeds and structural leaves. -/
noncomputable def amplitudeSeedExpectedQueries (p : FinDist J)
    (P : J → ObservedCircuit (Fin d)) (hP : ∀ j, observedWellFormed (P j))
    (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (rho : Operator d) : ℝ :=
  ∑ r : Σ j, Fin (observedLeafCount (P j)),
    instrumentProb (randomizedObservedInstrument p U hU P hP) rho r *
      (observedLeaf U (P r.1) r.2).queries

/-- The average identity comes from the actual randomized branch law. -/
theorem amplitude_seed_expected_eq_average (p : FinDist J)
    (P : J → ObservedCircuit (Fin d)) (hP : ∀ j, observedWellFormed (P j))
    (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (rho : Operator d) :
    amplitudeSeedExpectedQueries p P hP U hU rho =
      ∑ j, p.prob j * mixedExpectedQueries U (P j) rho :=
  randomized_observed_expected_cost p U hU P hP rho

/-- Positivity is obtained from the instrument, not an expected-cost assumption. -/
theorem amplitude_seed_expected_nonneg (p : FinDist J)
    (P : J → ObservedCircuit (Fin d)) (hP : ∀ j, observedWellFormed (P j))
    (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (rho : Operator d) (hrho : rho.PosSemidef) :
    0 ≤ amplitudeSeedExpectedQueries p P hP U hU rho := by
  unfold amplitudeSeedExpectedQueries
  exact Finset.sum_nonneg fun r _ => mul_nonneg
    (instrumentProb_nonneg (randomizedObservedInstrument p U hU P hP) hrho r)
    (Nat.cast_nonneg _)

/-- Expected-cost hybrid for the actual randomized event mass. -/
theorem amplitude_seed_event_expected_hybrid (p : FinDist J)
    (P : J → ObservedCircuit (Fin d)) (hP : ∀ j, observedWellFormed (P j))
    (U V : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (rho : Operator d) (hrho : rho.PosSemidef)
    (E : J → List (ℕ × ℕ) → Prop) :
    |amplitudeSeedEventMass p P hP U hU rho E -
      amplitudeSeedEventMass p P hP V hV rho E| ≤
      ‖U - V‖ * amplitudeSeedExpectedQueries p P hP U hU rho := by
  rw [amplitude_seed_event_eq_average, amplitude_seed_event_eq_average,
    amplitude_seed_expected_eq_average, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub, abs_mul, abs_of_nonneg (p.nonneg j)]
  have h := Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.amplitude_record_expected_hybrid U V hU hV (P j) (hP j) rho hrho
    (fun record => if E j record then (1 : ℝ) else 0)
    (by intro record; split_ifs <;> norm_num)
  calc
    _ ≤ p.prob j * (‖U - V‖ * mixedExpectedQueries U (P j) rho) :=
      mul_le_mul_of_nonneg_left h (p.nonneg j)
    _ = _ := by ring

/-- The same output gap is bounded by either oracle's own expected cost. -/
theorem amplitude_seed_event_expected_hybrid_both (p : FinDist J)
    (P : J → ObservedCircuit (Fin d)) (hP : ∀ j, observedWellFormed (P j))
    (U V : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (rho : Operator d) (hrho : rho.PosSemidef)
    (E : J → List (ℕ × ℕ) → Prop) :
    (|amplitudeSeedEventMass p P hP U hU rho E -
      amplitudeSeedEventMass p P hP V hV rho E| ≤
      ‖U - V‖ * amplitudeSeedExpectedQueries p P hP U hU rho) ∧
    (|amplitudeSeedEventMass p P hP U hU rho E -
      amplitudeSeedEventMass p P hP V hV rho E| ≤
      ‖U - V‖ * amplitudeSeedExpectedQueries p P hP V hV rho) := by
  refine ⟨amplitude_seed_event_expected_hybrid p P hP U V hU hV rho hrho E, ?_⟩
  simpa only [abs_sub_comm, norm_sub_rev] using
    amplitude_seed_event_expected_hybrid p P hP V U hV hU rho hrho E

/-- Both hard oracles pay in expectation, without any worst-path cap premise. -/
theorem amplitude_seed_two_point_expected_lower (p : FinDist J)
    (P : J → ObservedCircuit (Fin d)) (hP : ∀ j, observedWellFormed (P j))
    (U V : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (rho : Operator d) (hrho : rho.PosSemidef) (htrace : (trace rho).re = 1)
    (decode : J → List (ℕ × ℕ) → ℝ) (a b epsilon : ℝ)
    (hsep : 2 * epsilon < b - a)
    (hsuccessU : (2 / 3 : ℝ) ≤ amplitudeSeedEventMass p P hP U hU rho
      (fun j record => |decode j record - a| ≤ epsilon))
    (hsuccessV : (2 / 3 : ℝ) ≤ amplitudeSeedEventMass p P hP V hV rho
      (fun j record => |decode j record - b| ≤ epsilon)) :
    ((1 / 3 : ℝ) ≤ ‖U - V‖ * amplitudeSeedExpectedQueries p P hP U hU rho) ∧
    ((1 / 3 : ℝ) ≤ ‖U - V‖ * amplitudeSeedExpectedQueries p P hP V hV rho) := by
  have hdisjoint : ∀ j record,
      ¬ (|decode j record - a| ≤ epsilon ∧ |decode j record - b| ≤ epsilon) := by
    intro j record hgood
    have ha := (abs_le.mp hgood.1).2
    have hb := (abs_le.mp hgood.2).1
    linarith
  have htotal := amplitude_seed_disjoint_event_mass_le_trace p P hP V hV rho hrho
    (fun j record => |decode j record - a| ≤ epsilon)
    (fun j record => |decode j record - b| ≤ epsilon) hdisjoint
  rw [htrace] at htotal
  have hgap : (1 / 3 : ℝ) ≤
      amplitudeSeedEventMass p P hP U hU rho (fun j record => |decode j record - a| ≤ epsilon) -
        amplitudeSeedEventMass p P hP V hV rho
          (fun j record => |decode j record - a| ≤ epsilon) := by linarith
  have hb := amplitude_seed_event_expected_hybrid_both p P hP U V hU hV rho hrho
    (fun j record => |decode j record - a| ≤ epsilon)
  exact ⟨hgap.trans ((le_abs_self _).trans hb.1),
    hgap.trans ((le_abs_self _).trans hb.2)⟩

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

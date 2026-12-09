import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse.RiskContinuity
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse.LeafRecords
import Qatlib.Concepts.AdversaryBounds.AdvDuality.RandomizedObservedExecution
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.ObservedRisk
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.ProjectiveRisk
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Risk of an actual finite seed instrument

The seed distribution, control trees, and decoder table are fixed independently
of the unknown unitary. The risk is defined from the real randomized Kraus
instrument. Its average-risk identity and common continuity bound are proved
from that execution, rather than supplied as distribution assumptions.
-/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- The decoder reads seed and structural leaf; it has no unknown-oracle argument. -/
noncomputable def finiteSeedDecode (P : J → ObservedCircuit (Fin d))
    (decode : J → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (r : Σ j, Fin (observedLeafCount (P j))) : Matrix.unitaryGroup (Fin d) ℂ :=
  decode r.1 (leafRecord (P r.1) r.2)

/-- Squared projective risk of the actual finite randomized instrument. -/
noncomputable def finiteSeedRisk (p : FinDist J) (P : J → ObservedCircuit (Fin d))
    (hP : ∀ j, observedWellFormed (P j))
    (decode : J → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (ρ : Operator d) : ℝ :=
  ∑ r : Σ j, Fin (observedLeafCount (P j)),
    instrumentProb (randomizedObservedInstrument p U hU P hP) ρ r *
      (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.dpo U (finiteSeedDecode P decode r)) ^ 2

/-- The actual randomized law gives the seed average of actual program risks. -/
theorem finite_seed_risk_eq_average (p : FinDist J) (P : J → ObservedCircuit (Fin d))
    (hP : ∀ j, observedWellFormed (P j))
    (decode : J → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (ρ : Operator d) :
    finiteSeedRisk p P hP decode U hU ρ =
      ∑ j, p.prob j * observedProjectiveRisk U (P j) ρ (decode j) := by
  rw [finiteSeedRisk, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [observedProjectiveRisk, Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation_eq_instrument U hU (P j) (hP j),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(randomized_observed_branch_law p U hU P hP ρ j i).2]
  simp only [projectiveRecordLoss, finiteSeedDecode, observed_leaf_record, mul_assoc]

/-- Every seed obeys one syntax cap, so the whole actual risk has the same
`4(N+1)` continuity constant. Bad and zero-probability seeds are included. -/
theorem finite_seed_risk_lipschitz (p : FinDist J) (P : J → ObservedCircuit (Fin d))
    (hP : ∀ j, observedWellFormed (P j))
    (decode : J → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (N : ℕ) (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (U V : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Operator d) (hρ : ρ.PosSemidef) :
    |finiteSeedRisk p P hP decode U hU ρ - finiteSeedRisk p P hP decode V hV ρ|
      ≤ 4 * ((N : ℝ) + 1) * ‖U - V‖ * (trace ρ).re := by
  rw [finite_seed_risk_eq_average, finite_seed_risk_eq_average, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |p.prob j * observedProjectiveRisk U (P j) ρ (decode j) -
        p.prob j * observedProjectiveRisk V (P j) ρ (decode j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, p.prob j * (4 * ((N : ℝ) + 1) * ‖U - V‖ * (trace ρ).re) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul, abs_of_nonneg (p.nonneg j)]
      have hbudget : (observedQueryBudget (P j) : ℝ) ≤ N := by exact_mod_cast hN j
      have hmass : 0 ≤ (trace ρ).re := (RCLike.nonneg_iff.mp hρ.trace_nonneg).1
      apply mul_le_mul_of_nonneg_left _ (p.nonneg j)
      exact (observed_projective_risk_lipschitz U V hU hV (P j) (hP j) ρ hρ (decode j)).trans
        (by gcongr)
    _ = _ := by rw [← Finset.sum_mul, p.sum_one, one_mul]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse

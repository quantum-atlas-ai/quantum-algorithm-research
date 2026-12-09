import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseStatistics
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # Literal multiscale shots of the actual five-phase experiment

The shot allocation and classical record types are shared with the earlier
finite Ramsey analysis. Every physical path here is the new five-phase
ordinary-U program. The simultaneous event concerns the damped actual means,
not unit-visibility trigonometric signals or the old four-pulse execution.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators
variable {d : ℕ}

noncomputable def fiveScheduledProgram (B U0 : Operator d) (p m zero : Fin d)
    (L : ℕ) (r : FiveFreshCoins (ramseySchedulePower L)) :=
  fiveFreshProgram (fun _ => B) U0 p m zero (ramseySchedulePower L) r

/-- Physical full-batch mass, reindexed by an equivalence covering every record. -/
noncomputable def fiveScheduledMass (B U U0 : Operator d) (p m zero : Fin d)
    (hpm : p ≠ m) (L : ℕ) (omega : RamseyScheduleRecord L) : ℝ :=
  fiveFreshMass (fun _ => B) U U0 p m zero hpm (ramseySchedulePower L)
    (ramseyScheduleAxis L) (ramseyScheduleRecordsEquiv L omega)

noncomputable def fiveScheduleBlockLaw (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (p m zero : Fin d) (hpm : p ≠ m)
    (L : ℕ) (b : RamseyScheduleBlock L) : FinDist Bool :=
  fiveBasisOutcomeLaw B U U0 hB hU hU0 p m zero hpm (2^b.1.val) b.2

/-- Factorization follows from the new full-register experiment, not an assumed iid law. -/
theorem five_scheduled_mass_product (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (p m zero : Fin d) (hpm : p ≠ m)
    (L : ℕ) (omega : RamseyScheduleRecord L) :
    fiveScheduledMass B U U0 p m zero hpm L omega =
      ∏ b, (fiveScheduleBlockLaw B U U0 hB hU hU0 p m zero hpm L b).probOf (omega b) := by
  rw [fiveScheduledMass, five_fresh_mass_law (fun _ => B) U U0 (fun _ => hB) hU hU0]
  change (∏ i, (fiveScheduleBlockLaw B U U0 hB hU hU0 p m zero hpm L
    ((ramseyScheduleIndex L).symm i).1).prob
      (omega ((ramseyScheduleIndex L).symm i).1 ((ramseyScheduleIndex L).symm i).2)) = _
  rw [(ramseyScheduleIndex L).symm.prod_comp (fun t =>
    (fiveScheduleBlockLaw B U U0 hB hU hU0 p m zero hpm L t.1).prob (omega t.1 t.2)),
    Fintype.prod_sigma]
  rfl

theorem five_scheduled_mass_sum (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (p m zero : Fin d) (hpm : p ≠ m) (L : ℕ) :
    (∑ omega, fiveScheduledMass B U U0 p m zero hpm L omega) = 1 := by
  simp_rw [five_scheduled_mass_product B U U0 hB hU hU0 p m zero hpm]
  rw [← Fintype.prod_sum]
  simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.sum_probOf, Finset.prod_const_one]

/-- Every source instruction is forward data access or a supplied known gate. -/
theorem five_scheduled_forward (B U0 : Operator d) (p m zero : Fin d) (L : ℕ)
    (r : FiveFreshCoins (ramseySchedulePower L)) :
    ∀ s ∈ fiveScheduledProgram B U0 p m zero L r,
      s.source = .dataForward ∨ ∃ V, s.source = .gate V :=
  five_fresh_program_forward _ _ _ _ _ _ r

/-- The literal two-axis schedule has this maximum cost on every random path. -/
theorem five_scheduled_queries (B U0 : Operator d) (p m zero : Fin d) (L : ℕ)
    (r : FiveFreshCoins (ramseySchedulePower L)) :
    freshDataQueries (fiveScheduledProgram B U0 p m zero L r) =
      2 * ∑ j ∈ Finset.range (L + 1), ramseyShotCount L j * 2^j := by
  rw [fiveScheduledProgram, (five_fresh_program_counts _ _ _ _ _ _ _).1]
  have hi : (∑ i, ramseySchedulePower L i) = ∑ t : RamseyScheduleSlot L, 2 ^ t.1.1.val :=
    (ramseyScheduleIndex L).symm.sum_comp (fun t => 2 ^ t.1.1.val)
  rw [hi, Fintype.sum_sigma, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_id]
  rw [← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => ramseyShotCount L j * (2 : ℕ)^j)]

theorem five_scheduled_unitary (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (p m zero : Fin d) (hpm : p ≠ m) (L : ℕ)
    (r : FiveFreshCoins (ramseySchedulePower L)) :
    evaluateFresh U 1 (fiveScheduledProgram B U0 p m zero L r) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) (ramseyScheduleSize L)) ℂ :=
  five_fresh_program_unitary _ _ _ (fun _ => hB) hU hU0 p m zero hpm _ r

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators

private theorem five_product_failure_union {I : Type} [DecidableEq I]
    (p : I → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (s : Finset I) :
    1 - ∑ i ∈ s, (1 - p i) ≤ ∏ i ∈ s, p i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hz : 0 ≤ ∑ i ∈ s, (1 - p i) := Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (h1 i))
    have hm := mul_le_mul_of_nonneg_left ih (h0 a)
    have hc := mul_le_mul_of_nonneg_right (h1 a) hz
    nlinarith

section ScheduledStatistics
variable {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (plus minus zero : Fin d) (hpm : plus ≠ minus)

/-- All actual signed means are simultaneously estimated by the same physical record. -/
theorem five_scheduled_actual_all_good (L : ℕ) :
    23 / 24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      ∀ b, |ramseySignedAverage (omega b) -
        (2 * (fiveScheduleBlockLaw B U U0 hB hU hU0 plus minus zero hpm L b).prob true - 1)| < 1 / 16),
      fiveScheduledMass B U U0 plus minus zero hpm L omega := by
  let p := fiveScheduleBlockLaw B U U0 hB hU hU0 plus minus zero hpm L
  let good := fun b : RamseyScheduleBlock L => fun omega : Fin (ramseyShotCount L b.1) → Bool =>
    |ramseySignedAverage omega - (2 * (p b).prob true - 1)| < 1 / 16
  have hf : (∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L => ∀ b, good b (omega b)),
      fiveScheduledMass B U U0 plus minus zero hpm L omega) =
        ∏ b, (p b).probEvent (good b) := by
    simp_rw [five_scheduled_mass_product B U U0 hB hU hU0 plus minus zero hpm]
    simp only [Finset.sum_filter]
    rw [show (∑ omega : RamseyScheduleRecord L,
        if ∀ b, good b (omega b) then ∏ b, (p b).probOf (omega b) else 0) =
        ∑ omega : RamseyScheduleRecord L, ∏ b, if good b (omega b) then (p b).probOf (omega b) else 0 by
      apply Finset.sum_congr rfl
      intro omega _
      exact (Fintype.prod_ite_zero (p := fun b => good b (omega b))).symm]
    simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent, Finset.sum_filter]
    exact (Fintype.prod_sum
      (fun (b : RamseyScheduleBlock L) (r : Fin (ramseyShotCount L b.1) → Bool) =>
        if good b r then (p b).probOf r else 0)).symm
  have hnonneg (b : RamseyScheduleBlock L) : 0 ≤ (p b).probEvent (good b) :=
    Finset.sum_nonneg (fun omega _ => Finset.prod_nonneg (fun i _ => (p b).nonneg (omega i)))
  have hleone (b : RamseyScheduleBlock L) : (p b).probEvent (good b) ≤ 1 := by
    calc
      _ ≤ ∑ omega : Fin (ramseyShotCount L b.1) → Bool, (p b).probOf omega := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro omega _ _
        exact Finset.prod_nonneg (fun i _ => (p b).nonneg (omega i))
      _ = 1 := (p b).sum_probOf _
  have hprod := five_product_failure_union (fun b => (p b).probEvent (good b)) hnonneg hleone Finset.univ
  have hloss : (∑ b, (1 - (p b).probEvent (good b))) ≤ 1 / 24 := by
    calc
      _ ≤ ∑ b : RamseyScheduleBlock L, ramseyStageFailure L b.1 := by
        apply Finset.sum_le_sum
        intro b _
        have hb := ramsey_shots_success (p b) L b.1
        change 1 - ramseyStageFailure L b.1 ≤ (p b).probEvent (good b) at hb
        linarith
      _ = 2 * ∑ j : Fin (L + 1), ramseyStageFailure L j := by
        rw [Fintype.sum_prod_type]
        simp [two_mul, Finset.sum_add_distrib]
      _ ≤ 1 / 24 := by linarith [ramsey_stage_failure_sum L]
  change 23 / 24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
    ∀ b, good b (omega b)), fiveScheduledMass B U U0 plus minus zero hpm L omega
  rw [hf]
  linarith

include hB hU hU0 in
/-- Every level and axis simultaneously estimates its true damped phase signal. -/
theorem five_scheduled_signal_success (L : ℕ) :
    let z := (B.conjTranspose * (U0.conjTranspose * U) * B) plus plus *
      star ((B.conjTranspose * (U0.conjTranspose * U) * B) minus minus)
    23 / 24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      ∀ b, |fiveEmpiricalMean (omega b) - fivePhaseQuadrature b.2 (z^(2^b.1.val))| < 1 / 16),
      fiveScheduledMass B U U0 plus minus zero hpm L omega := by
  have hmean {n : ℕ} (omega : Fin n → Bool) :
      fiveEmpiricalMean omega = ramseySignedAverage omega := rfl
  simpa only [hmean, fiveScheduleBlockLaw, five_basis_outcome_mean] using
    five_scheduled_actual_all_good B U U0 hB hU hU0 plus minus zero hpm L

end ScheduledStatistics
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped BigOperators

/-- A budget for the chosen maximum depth; tau is not yet an amplitude-error guarantee. -/
theorem five_scheduled_query_bound {d : ℕ} (B U0 : Operator d) (p m zero : Fin d)
    (tau : ℝ) (ht0 : 0 < tau) (ht1 : tau < 1/4)
    (r : FiveFreshCoins (ramseySchedulePower (ramseyFinalLevel tau))) :
    (freshDataQueries (fiveScheduledProgram B U0 p m zero (ramseyFinalLevel tau) r) : ℝ) <
      10000 / tau := by
  have he : (dyadicQueryCount (ramseyFinalLevel tau) (ramseyShotCount (ramseyFinalLevel tau)) : ℝ) =
      4 * (freshDataQueries (fiveScheduledProgram B U0 p m zero (ramseyFinalLevel tau) r) : ℝ) := by
    rw [five_scheduled_queries, dyadicQueryCount]
    push_cast
    ring
  have hb := ramsey_fine_query_count tau ht0 ht1
  rw [he, show (40000 : ℝ) / tau = 4 * (10000 / tau) by ring] at hb
  linarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

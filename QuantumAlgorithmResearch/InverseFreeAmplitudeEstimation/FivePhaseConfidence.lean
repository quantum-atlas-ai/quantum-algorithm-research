import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseRepetition
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.AmplitudeCore.InvFreeSampling.BernoulliTail
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # Fixed-cost confidence for the actual bounded-depth phase protocol

Three fully executed repetitions produce a min/max median. No repeated trial
is free, and neither the median nor the quantum program knows the true phase.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The middle order statistic of three real reports, defined even on bad records. -/
noncomputable def fiveMedian3 (v : Fin 3 → ℝ) : ℝ :=
  max (min (v 0) (v 1)) (max (min (v 0) (v 2)) (min (v 1) (v 2)))

/-- Any two accurate real reports constrain the computed median. -/
theorem five_median3_two_good (v : Fin 3 → ℝ) (theta e : ℝ)
    (h : (|v 0-theta| ≤ e ∧ |v 1-theta| ≤ e) ∨
      (|v 0-theta| ≤ e ∧ |v 2-theta| ≤ e) ∨ (|v 1-theta| ≤ e ∧ |v 2-theta| ≤ e)) :
    |fiveMedian3 v-theta| ≤ e := by
  have hb (i : Fin 3) (hi : |v i-theta| ≤ e) : theta-e ≤ v i ∧ v i ≤ theta+e := by
    have hh := abs_le.mp hi
    constructor <;> linarith
  have finish (hl : theta-e ≤ fiveMedian3 v) (hu : fiveMedian3 v ≤ theta+e) :
      |fiveMedian3 v-theta| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases h with h | h | h
  · have h0 := hb 0 h.1; have h1 := hb 1 h.2
    apply finish
    · exact (le_min h0.1 h1.1).trans (le_max_left _ _)
    · exact max_le ((min_le_left _ _).trans h0.2)
        (max_le ((min_le_left _ _).trans h0.2) ((min_le_left _ _).trans h1.2))
  · have h0 := hb 0 h.1; have h2 := hb 2 h.2
    apply finish
    · exact (le_min h0.1 h2.1).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact max_le ((min_le_left _ _).trans h0.2)
        (max_le ((min_le_left _ _).trans h0.2) ((min_le_right _ _).trans h2.2))
  · have h1 := hb 1 h.1; have h2 := hb 2 h.2
    apply finish
    · exact (le_min h1.1 h2.1).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact max_le ((min_le_right _ _).trans h1.2)
        (max_le ((min_le_right _ _).trans h2.2) ((min_le_left _ _).trans h1.2))

private theorem median_bad_indicator (v : Fin 3 → ℝ) (theta e : ℝ) :
    (if e < |fiveMedian3 v-theta| then (1 : ℝ) else 0) ≤
      (if e < |v 0-theta| then 1 else 0)*(if e < |v 1-theta| then 1 else 0) +
      (if e < |v 0-theta| then 1 else 0)*(if e < |v 2-theta| then 1 else 0) +
      (if e < |v 1-theta| then 1 else 0)*(if e < |v 2-theta| then 1 else 0) := by
  by_cases hm : e < |fiveMedian3 v-theta|
  · have hp : (e < |v 0-theta| ∧ e < |v 1-theta|) ∨
        (e < |v 0-theta| ∧ e < |v 2-theta|) ∨ (e < |v 1-theta| ∧ e < |v 2-theta|) := by
      by_cases h0 : e < |v 0-theta|
      · by_cases h1 : e < |v 1-theta|
        · exact Or.inl ⟨h0,h1⟩
        · by_cases h2 : e < |v 2-theta|
          · exact Or.inr (Or.inl ⟨h0,h2⟩)
          · exact (not_lt_of_ge (five_median3_two_good v theta e
              (Or.inr (Or.inr ⟨le_of_not_gt h1,le_of_not_gt h2⟩))) hm).elim
      · by_cases h1 : e < |v 1-theta|
        · by_cases h2 : e < |v 2-theta|
          · exact Or.inr (Or.inr ⟨h1,h2⟩)
          · exact (not_lt_of_ge (five_median3_two_good v theta e
              (Or.inr (Or.inl ⟨le_of_not_gt h0,le_of_not_gt h2⟩))) hm).elim
        · exact (not_lt_of_ge (five_median3_two_good v theta e
            (Or.inl ⟨le_of_not_gt h0,le_of_not_gt h1⟩)) hm).elim
    rcases hp with ⟨h0,h1⟩ | ⟨h0,h2⟩ | ⟨h1,h2⟩
    · simp only [if_pos hm, if_pos h0, if_pos h1]; split_ifs <;> norm_num
    · simp only [if_pos hm, if_pos h0, if_pos h2]; split_ifs <;> norm_num
    · simp only [if_pos hm, if_pos h1, if_pos h2]; split_ifs <;> norm_num
  · rw [if_neg hm]
    positivity

private theorem triple_expect_product {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f g h : X → ℝ) :
    (∑ omega : Fin 3 → X, p.probOf omega*(f (omega 0)*g (omega 1)*h (omega 2))) =
      p.expect f*p.expect g*p.expect h := by
  have hp := p.expect_prod ![f,g,h]
  simpa [Fin.prod_univ_succ, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect, mul_assoc] using hp

/-- Elementary three-repetition median bound; used only after physical independence is proved. -/
private theorem median_three_failure {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (v : X → ℝ) (theta e : ℝ)
    (hbad : (∑ x ∈ Finset.univ.filter (fun x => e < |v x-theta|), p.prob x) ≤ 1/16) :
    p.probEvent (fun omega : Fin 3 → X => e < |fiveMedian3 (fun i => v (omega i))-theta|) ≤ 3/256 := by
  let b := fun x => if e < |v x-theta| then (1 : ℝ) else 0
  have hb : p.expect b ≤ 1/16 := by
    simpa only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect, b, mul_ite, mul_one, mul_zero, Finset.sum_filter] using hbad
  have hb0 : 0 ≤ p.expect b := Finset.sum_nonneg (fun x _ => mul_nonneg (p.nonneg x) (by dsimp [b]; positivity))
  have h01 := triple_expect_product p b b (fun _ => 1)
  have h02 := triple_expect_product p b (fun _ => 1) b
  have h12 := triple_expect_product p (fun _ => 1) b b
  simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect_const, mul_one, one_mul] at h01 h02 h12
  have hbound : p.probEvent (fun omega : Fin 3 → X => e < |fiveMedian3 (fun i => v (omega i))-theta|) ≤
      ∑ omega : Fin 3 → X, p.probOf omega*
        (b (omega 0)*b (omega 1)+b (omega 0)*b (omega 2)+b (omega 1)*b (omega 2)) := by
    simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro omega _
    have hp : 0 ≤ p.probOf omega := Finset.prod_nonneg (fun i _ => p.nonneg (omega i))
    have hm := mul_le_mul_of_nonneg_left (median_bad_indicator (fun i => v (omega i)) theta e) hp
    simpa only [mul_ite, mul_one, mul_zero, b] using hm
  simp_rw [mul_add] at hbound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h01, h02, h12] at hbound
  have hs := (sq_le_sq₀ hb0 (by norm_num : (0 : ℝ) ≤ 1/16)).mpr hb
  nlinarith

noncomputable def fiveConfidentEstimate (delta tau : ℝ) (omega : FiveRepeatedRecord 3 delta tau) : ℝ :=
  fiveMedian3 (fun i => fivePrecisionEstimate delta tau (omega i))

/-- Three paid executions give a confidence sufficient for three R08 phase axes.
The true phase, prior estimate and visibility are not input data of the program or report. -/
theorem five_confident_success_and_queries {d : ℕ} (B U U0 : Operator d)
    (hB : B ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (hd : delta ≤ 1/32)
    (hc : ∃ zeta : ℂ, ‖zeta‖=1 ∧ ‖U-zeta•U0‖ ≤ delta)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    let z := (B.conjTranspose*(U0.conjTranspose*U)*B) p p *
      star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)
    (253/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : FiveRepeatedRecord 3 delta tau => |fiveConfidentEstimate delta tau omega-z.arg| ≤ tau),
      fiveRepeatedMass B U U0 p m zero hpm 3 delta tau omega) ∧
    (∀ r : FiveFreshCoins (fiveRepeatedPower 3 delta tau),
      (freshDataQueries (fiveRepeatedProgram B U0 p m zero 3 delta tau r) : ℝ) ≤
        600000*(1/tau+delta^2/tau^2)) := by
  let P := fivePrecisionLaw B U U0 hB hU hU0 p m zero hpm delta tau
  let v := fivePrecisionEstimate delta tau
  let z := (B.conjTranspose*(U0.conjTranspose*U)*B) p p *
    star ((B.conjTranspose*(U0.conjTranspose*U)*B) m m)
  have hbase := five_precision_success_and_queries B U U0 hB hU hU0 p m zero hpm delta tau hd hc ht0 ht1
  have hgood : 1081/1152 ≤ ∑ x ∈ Finset.univ.filter (fun x => |v x-z.arg| ≤ tau), P.prob x := hbase.1
  have hpartition : (∑ x ∈ Finset.univ.filter (fun x => |v x-z.arg| ≤ tau), P.prob x) +
      (∑ x ∈ Finset.univ.filter (fun x => tau < |v x-z.arg|), P.prob x) = 1 := by
    rw [← P.sum_one]
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : |v x-z.arg| ≤ tau
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have hbad : (∑ x ∈ Finset.univ.filter (fun x => tau < |v x-z.arg|), P.prob x) ≤ 1/16 := by linarith
  have hmed := median_three_failure P v z.arg tau hbad
  have hcomp := Qatlib.Concepts.AmplitudeCore.InvFreeSampling.probEvent_compl P (fun omega : Fin 3 → FivePrecisionRecord delta tau =>
    |fiveMedian3 (fun i => v (omega i))-z.arg| ≤ tau)
  simp only [not_le] at hcomp
  constructor
  · simp_rw [five_repeated_mass_product B U U0 hB hU hU0 p m zero hpm]
    change 253/256 ≤ P.probEvent (fun omega : Fin 3 → FivePrecisionRecord delta tau =>
      |fiveMedian3 (fun i => v (omega i))-z.arg| ≤ tau)
    linarith
  · intro r
    have hcost := hbase.2 (fun _ => fiveZeroRecord _)
    rw [fivePrecisionProgram, five_combined_queries] at hcost
    rw [five_repeated_queries, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

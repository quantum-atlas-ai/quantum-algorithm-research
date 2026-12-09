import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Combination
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse.FiniteSeedRisk
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-!
# Finite quadrature of execution-derived seed risk

A single finite convex combination approximates the source risk vector on an
entire finite target grid. The weights are selected before all grid targets
are quantified, and the resulting risk is that of the actual randomized
instrument. This is an intermediate weighted selection: it neither constructs
HKOT's source algorithm nor supplies its unproved risk or measurability claims.

The second bridge extends a certified grid upper bound to all unitary targets
using the already proved actual-risk continuity and every seed's syntax cap.
-/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse

open MeasureTheory Set Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

private theorem finite_mean_quadrature {S T : Type} [MeasurableSpace S] [Fintype T]
    (μ : Measure S) [IsProbabilityMeasure μ] (F : S → T → ℝ)
    (hF : Integrable F μ) (η : ℝ) (hη : 0 < η) :
    ∃ (s : Finset S) (w : S → ℝ), (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = 1 ∧
      ‖(∑ i ∈ s, w i • F i) - ∫ i, F i ∂μ‖ < η := by
  have hmean : (∫ i, F i ∂μ) ∈ closure (convexHull ℝ (range F)) :=
    (convex_convexHull ℝ (range F)).closure.integral_mem isClosed_closure
      (ae_of_all μ fun i => subset_closure (subset_convexHull ℝ (range F) (mem_range_self i))) hF
  obtain ⟨x, hx, hclose⟩ := Metric.mem_closure_iff.mp hmean η hη
  obtain ⟨s, w, hw0, hw1, hwx⟩ :=
    (convexHull_range_eq_exists_affineCombination F).le hx
  refine ⟨s, w, hw0, hw1, ?_⟩
  rw [← hwx, Finset.affineCombination_eq_linear_combination s F w hw1] at hclose
  simpa only [dist_eq_norm, norm_sub_rev] using hclose

/-- One finite weighted seed table approximates the actual source risk at
every target of the chosen grid simultaneously. Integrability is explicit;
no good-event bound or source tomography theorem is assumed here. -/
theorem finite_source_grid_risk_approx {S T : Type} [MeasurableSpace S] [Fintype T]
    {d : ℕ} (μ : Measure S) [IsProbabilityMeasure μ]
    (P : S → ObservedCircuit (Fin d)) (hP : ∀ s, observedWellFormed (P s))
    (decode : S → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Operator d) (targets : T → Matrix.unitaryGroup (Fin d) ℂ)
    (hF : Integrable (fun s => fun t => observedProjectiveRisk (targets t) (P s) ρ (decode s)) μ)
    (η : ℝ) (hη : 0 < η) :
    ∃ (s : Finset S) (p : FinDist s), ∀ t,
      |finiteSeedRisk p (fun j => P j) (fun j => hP j) (fun j => decode j)
          (targets t) (targets t).property ρ -
        (∫ j, (fun t => observedProjectiveRisk (targets t) (P j) ρ (decode j)) ∂μ) t| < η := by
  let F : S → T → ℝ := fun s t => observedProjectiveRisk (targets t) (P s) ρ (decode s)
  obtain ⟨s, w, hw0, hw1, hnorm⟩ := finite_mean_quadrature μ F hF η hη
  let p : FinDist s :=
    { prob j := w j
      nonneg j := hw0 j j.property
      sum_one := by simpa only [Finset.sum_coe_sort] using hw1 }
  refine ⟨s, p, ?_⟩
  intro t
  have ht := (norm_le_pi_norm ((∑ j ∈ s, w j • F j) - ∫ j, F j ∂μ) t).trans_lt hnorm
  rw [finite_seed_risk_eq_average]
  change |(∑ j : s, (fun i : S => w i * F i t) j) - (∫ j, F j ∂μ) t| < η
  rw [Finset.sum_coe_sort s (fun i : S => w i * F i t)]
  simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Real.norm_eq_abs] using ht

/-- A fixed finite seed family certified on one covering target grid is
certified on all unknown unitaries, with the common `4(N+1)` mesh penalty.
The cap includes every seed, regardless of its probability or output quality. -/
theorem finite_seed_grid_upper_extension {J T : Type} [Fintype J] [DecidableEq J]
    [Fintype T] {d : ℕ} (p : FinDist J) (P : J → ObservedCircuit (Fin d))
    (hP : ∀ j, observedWellFormed (P j))
    (decode : J → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Operator d) (hρ : IsDensityOperator ρ) (N : ℕ)
    (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (targets : T → Matrix.unitaryGroup (Fin d) ℂ) (h R : ℝ)
    (hcover : ∀ (U : Operator d), U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      ∃ t, ‖U - (targets t : Operator d)‖ ≤ h)
    (hgrid : ∀ t, finiteSeedRisk p P hP decode (targets t) (targets t).property ρ ≤ R) :
    ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
      finiteSeedRisk p P hP decode U hU ρ ≤ R + 4 * ((N : ℝ) + 1) * h := by
  intro U hU
  obtain ⟨t, ht⟩ := hcover U hU
  have hdiff := finite_seed_risk_lipschitz p P hP decode N hN U (targets t)
    hU (targets t).property ρ hρ.1
  rw [hρ.2] at hdiff
  simp only [Complex.one_re, mul_one] at hdiff
  have hu := (le_abs_self (finiteSeedRisk p P hP decode U hU ρ -
    finiteSeedRisk p P hP decode (targets t) (targets t).property ρ)).trans hdiff
  have hnorm := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4 * ((N : ℝ) + 1))
  linarith [hgrid t]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse

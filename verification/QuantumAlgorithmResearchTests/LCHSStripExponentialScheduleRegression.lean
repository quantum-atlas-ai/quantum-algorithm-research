import QuantumAlgorithmResearch.LCHSCommutatorScaling.StripExponentialSchedule
/-!
# Strip-Exponential Kernel Moments and Moment-Adaptive Schedule Regression Tests

Strict consumer regression suite for `StripExponentialScheduleModel.lean` and
`StripExponentialSchedule.lean`:
1. Independently restated literal specifications for Propositions
   `prop:strip-exponential-kernel-moments`, `prop:moment-adaptive-schedule`, and
   `prop:bounded-pauli-direct` of `sections/moment_comparison.tex`.
2. Concrete strip-exponential profile, envelope peak bound, and two-node discrete
   quadrature root-moment consumer.
3. Concrete moment-adaptive step-depth comparison (`s = 5`, `b = 32`) contrasting
   constant strip-exponential depth `r = 4` against tapered depth `r = 20` and
   non-adaptive truncation cutoff `R_α = 16`.
4. Concrete bounded single-qubit Pauli direct comparator (`‖G‖ ≤ B = 3`, `T = 1`,
   `r = 1`, `q = 12`, `ε = 1 / 4`, `S = 7 / 2`).
5. Axiom audit on all primary theorems.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.LCHSStripExponentialSchedule

open QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped BigOperators

/-! ## 1. Independently Restated Literal Specifications -/

/-- Independently restated specification of Proposition `prop:strip-exponential-kernel-moments`. -/
def StripExponentialKernelMomentSpec : Prop :=
  (∀ (α x : ℝ) (q : ℕ), 0 < α → 0 ≤ x →
    0 ≤ stripExponentialProfile α x q ∧
    stripExponentialProfile α x q ≤ stripExponentialEnvelope α x q ∧
    stripExponentialEnvelope α x q ≤ ((q : ℝ) / (α * Real.exp 1)) ^ q ∧
    stripExponentialProfile α x q ≤ ((q : ℝ) / α) ^ q) ∧
  (∀ (K : ℕ) (w k : Fin K → ℝ) (α C_grid : ℝ) (q : ℕ),
    1 ≤ q → StripExponentialGridMajorization w k α C_grid q →
    0 ≤ discreteQuadratureMoment w k q ∧
    (discreteQuadratureMoment w k q) ^ (1 / (q : ℝ)) ≤
      C_grid ^ (1 / (q : ℝ)) * ((q : ℝ) / α))

theorem strip_exponential_kernel_moment_spec_holds :
    StripExponentialKernelMomentSpec := by
  refine ⟨fun α x q hα hx => ?_, fun K w k α C_grid q hq hgrid =>
    strip_exponential_grid_root_bound w k α C_grid q hq hgrid⟩
  obtain ⟨h0, hle⟩ := stripExponentialProfile_le_envelope α x q hx
  have hpeak := stripExponentialEnvelope_le_peak_bound α x q hα hx
  obtain ⟨hprof_peak, hpeak_le⟩ := stripExponentialProfile_le_peak_bound α x q hα hx
  exact ⟨h0, hle, hpeak, hprof_peak.trans hpeak_le⟩

/-- Independently restated specification of Proposition `prop:moment-adaptive-schedule`. -/
def MomentAdaptiveScheduleSpec : Prop :=
  (∀ (C_moment T : ℝ) (r q : ℕ),
    0 < C_moment → 0 < T → 1 ≤ q →
    stripExponentialDepthThreshold C_moment T ≤ (r : ℝ) →
    momentAdaptiveErrorTerm C_moment T r q = (C_moment * T / (r : ℝ)) ^ q ∧
    momentAdaptiveErrorTerm C_moment T r q ≤ (1 / 2 : ℝ) ^ q ∧
    (C_moment * T / (r : ℝ)) ^ q ≤ (1 / 2 : ℝ) ^ q) ∧
  (∀ (C₀ T : ℝ) (p s : ℕ),
    0 ≤ C₀ → 0 ≤ T → 1 ≤ s →
    stripExponentialDepthThreshold C₀ T =
      (1 / (s : ℝ)) * taperedDepthThreshold C₀ T s ∧
    stripExponentialDepthThreshold C₀ T ≤ taperedDepthThreshold C₀ T s ∧
    stripExponentialMomentProxy C₀ p ≤ taperedMomentProxy C₀ p s)

theorem moment_adaptive_schedule_spec_holds : MomentAdaptiveScheduleSpec := by
  refine ⟨fun C_moment T r q hC hT hq hr => ?_,
    strip_exponential_vs_tapered_depth_threshold⟩
  have heq := momentAdaptiveErrorTerm_eq_reduced C_moment T r q hq
  obtain ⟨h1, h2⟩ := moment_adaptive_constant_depth_contraction C_moment T r q hC hT hq hr
  exact ⟨heq, h1, h2⟩

/-- Independently restated specification of Proposition `prop:bounded-pauli-direct`. -/
def BoundedPauliDirectSpec : Prop :=
  (∀ (B T : ℝ) (r q : ℕ),
    0 ≤ B → 0 ≤ T → 1 ≤ r → 1 ≤ q → 4 * B * T ≤ (q : ℝ) * (r : ℝ) →
    boundedPauliDirectStepError B T r q ≤ (1 / 2 : ℝ) ^ q) ∧
  (∀ (B T : ℝ) (q : ℕ),
    0 ≤ B → 0 ≤ T → 1 ≤ q → 4 * B * T ≤ (q : ℝ) →
    boundedPauliDirectStepError B T 1 q ≤ (1 / 2 : ℝ) ^ q) ∧
  (∀ (ε S : ℝ),
    0 < ε → ε ≤ 1 → 0 < S → S ≤ 4 →
    let δ := ε / 4096
    let e := directPauliBlockError δ S ε
    e < ε / 128 ∧
    directPauliTraceErrorBound e < ε ∧
    (1 / 64 : ℝ) < directPauliAmplitudeLowerBound e S)

theorem bounded_pauli_direct_spec_holds : BoundedPauliDirectSpec :=
  ⟨bounded_pauli_direct_step_contraction,
   bounded_pauli_direct_unit_depth,
   direct_pauli_block_budget_bounds⟩

/-! ## 2. Concrete Strip-Exponential Profile and Two-Node Quadrature Consumer -/

theorem concrete_strip_exponential_two_node_consumer :
    let w : Fin 2 → ℝ := ![(1 / 2 : ℝ), (1 / 2 : ℝ)]
    let k : Fin 2 → ℝ := ![(-2 : ℝ), (2 : ℝ)]
    discreteQuadratureMoment w k 4 = 16 ∧
    StripExponentialGridMajorization w k 2 1 4 ∧
    (discreteQuadratureMoment w k 4) ^ (1 / (4 : ℝ)) ≤ 2 := by
  let w : Fin 2 → ℝ := ![(1 / 2 : ℝ), (1 / 2 : ℝ)]
  let k : Fin 2 → ℝ := ![(-2 : ℝ), (2 : ℝ)]
  have hmom : discreteQuadratureMoment w k 4 = 16 := by
    unfold discreteQuadratureMoment
    simp [Fin.sum_univ_two, w, k]
    norm_num
  have hgrid : StripExponentialGridMajorization w k 2 1 4 := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [w]
    · rw [hmom]
      norm_num
  have hroot := (strip_exponential_grid_root_bound w k 2 1 4 (by decide) hgrid).2
  rw [Real.one_rpow, one_mul] at hroot
  have h42 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
  rw [h42] at hroot
  exact ⟨hmom, hgrid, hroot⟩

/-! ## 3. Concrete Moment-Adaptive Schedule vs Tapered and Non-Adaptive Cutoff -/

theorem concrete_schedule_comparison_consumer :
    stripExponentialDepthThreshold 2 1 = 4 ∧
    taperedDepthThreshold 2 1 5 = 20 ∧
    stripExponentialDepthThreshold 2 1 = (1 / 5 : ℝ) * taperedDepthThreshold 2 1 5 ∧
    momentAdaptiveErrorTerm 2 1 4 6 = 1 / 64 ∧
    1 ≤ nonAdaptiveCutoffRatio (stripTruncationRadius 1 2 32) 6 ∧
    stripExponentialEnvelope 2 (stripTruncationRadius 1 2 32) 6 ≤
      (3 / Real.exp 1) ^ (6 : ℕ) := by
  have hd_strip : stripExponentialDepthThreshold 2 1 = 4 := by
    norm_num [stripExponentialDepthThreshold]
  have hd_taper : taperedDepthThreshold 2 1 5 = 20 := by
    norm_num [taperedDepthThreshold]
  have hratio := (strip_exponential_vs_tapered_depth_threshold 2 1 6 5
    (by norm_num) (by norm_num) (by decide)).1
  have herr : momentAdaptiveErrorTerm 2 1 4 6 = 1 / 64 := by
    norm_num [momentAdaptiveErrorTerm]
  have hcutoff := non_adaptive_cutoff_vs_strip_exponential 1 2 32 6
    (by norm_num) (by norm_num)
  dsimp only at hcutoff
  have hR : (6 : ℝ) ≤ stripTruncationRadius 1 2 32 := by
    norm_num [stripTruncationRadius]
  have hnonadapt := hcutoff.1 (by decide) hR
  have hpeak := hcutoff.2.2
  have h3e : ((6 : ℕ) : ℝ) / (2 * Real.exp 1) = 3 / Real.exp 1 := by ring
  rw [h3e] at hpeak
  exact ⟨hd_strip, hd_taper, by simpa using hratio, herr, hnonadapt, hpeak⟩

/-! ## 4. Concrete Bounded Single-Qubit Pauli Direct Consumer -/

/-- At `‖G‖ ≤ B = 3`, `T = 1`, `r = 1`, `q = 12` (`4 B T = 12 ≤ q`), and
`ε = 1 / 4`, `S = 7 / 2 ≤ 4`: verifies single-step contraction `(1 / 2) ^ 12 = 1 / 4096`
and the direct block-encoding / trace-norm / amplitude guarantees. -/
theorem concrete_bounded_pauli_direct_consumer :
    boundedPauliNestedCommutatorBound 3 12 = 6 ^ (12 : ℕ) ∧
    boundedPauliDirectStepError 3 1 1 12 = 1 / 4096 ∧
    boundedPauliDirectStepError 3 1 1 12 ≤ (1 / 2 : ℝ) ^ (12 : ℕ) ∧
    directPauliBlockError ((1 / 4 : ℝ) / 4096) (7 / 2) (1 / 4) < (1 / 4 : ℝ) / 128 ∧
    directPauliTraceErrorBound
      (directPauliBlockError ((1 / 4 : ℝ) / 4096) (7 / 2) (1 / 4)) < 1 / 4 ∧
    (1 / 64 : ℝ) < directPauliAmplitudeLowerBound
      (directPauliBlockError ((1 / 4 : ℝ) / 4096) (7 / 2) (1 / 4)) (7 / 2) := by
  have hstep := bounded_pauli_direct_unit_depth 3 1 12
    (by norm_num) (by norm_num) (by decide) (by norm_num)
  have hbudget := direct_pauli_block_budget_bounds (1 / 4) (7 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num [boundedPauliNestedCommutatorBound],
    by norm_num [boundedPauliDirectStepError],
    hstep, hbudget.1, hbudget.2.1, hbudget.2.2⟩

/-! ## 5. Axiom Audit -/

#print axioms stripExponentialProfile_le_envelope
#print axioms stripExponentialEnvelope_le_peak_bound
#print axioms stripExponentialProfile_le_peak_bound
#print axioms strip_exponential_grid_root_bound
#print axioms pauli_moment_profile_bound
#print axioms momentAdaptiveErrorTerm_eq_reduced
#print axioms moment_adaptive_constant_depth_contraction
#print axioms strip_exponential_vs_tapered_depth_threshold
#print axioms non_adaptive_cutoff_vs_strip_exponential
#print axioms bounded_pauli_direct_step_contraction
#print axioms bounded_pauli_direct_unit_depth
#print axioms direct_pauli_block_budget_bounds
#print axioms strip_exponential_kernel_moment_spec_holds
#print axioms moment_adaptive_schedule_spec_holds
#print axioms bounded_pauli_direct_spec_holds
#print axioms concrete_strip_exponential_two_node_consumer
#print axioms concrete_schedule_comparison_consumer
#print axioms concrete_bounded_pauli_direct_consumer

end Qatlib.Tests.LCHSStripExponentialSchedule

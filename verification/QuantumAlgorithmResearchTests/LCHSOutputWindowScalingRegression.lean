import QuantumAlgorithmResearch.LCHSCommutatorScaling.OutputWindowScaling
/-!
# Output-Window Scaling, Averaged Coercivity, and Volterra Observability Transfer Regression Tests

Independently restated literal specifications, concrete numerical consumers, and axiom
audits for `OutputWindowScalingModel.lean` and `OutputWindowScaling.lean`
(`output_window_scaling.tex`).
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSOutputWindowScalingRegression

open QuantumAlgorithmResearch.LCHSCommutatorScaling.OutputWindowScaling

/-! ## Section 1: Independently Restated Specifications -/

/-- Literal specification of Lemma `lem:cubic-coloring-survival` and Theorem
`thm:critical-time-certificate-benchmark`:
antiderivative relation between the cut-energy bound and survival lower bound, and the
shrinking-time dyadic window `23 / 24 ≤ cubicColoringSurvivalLowerBound Δ Λ T` certifying
`τ₀ = 1 / 2`. -/
def CubicColoringSurvivalAndBenchmarkSpec : Prop :=
  (∀ Δ Λ T : ℝ,
    4 * cubicColoringEnergyBound Δ Λ T = 8 * Δ ^ 2 * Λ * T ^ 2 ∧
    1 - 4 * ((1 / 3) * (2 * Δ ^ 2 * Λ * T ^ 3)) =
      cubicColoringSurvivalLowerBound Δ Λ T) ∧
  (∀ Δ Λ T : ℝ, 0 < Δ → Λ * T ^ 3 ≤ 1 / (64 * Δ ^ 2) →
    23 / 24 ≤ cubicColoringSurvivalLowerBound Δ Λ T ∧
    (1 / 2 : ℝ) ^ 2 < 23 / 24 ∧
    (1 / 2 : ℝ) ^ 2 < cubicColoringSurvivalLowerBound Δ Λ T)

theorem cubicColoringSurvivalAndBenchmarkSpec_holds :
    CubicColoringSurvivalAndBenchmarkSpec :=
  ⟨cubic_coloring_survival_antiderivative_identity,
   fun _ _ _ hΔ hΛT => shrinking_time_certificate_window hΔ hΛT⟩

/-- Literal specification of Proposition `prop:averaged-dissipator-coercivity`, Lemma
`lem:volterra-observability-transfer`, and Corollary `cor:all-graph-coarse-decay`:
Volterra transfer bound, substitution of `M = 2 E` and `α = averagedDissipatorCoercivityAlpha`,
and unit-time lower-bound inequalities `N / 3 ≤ N - 2`, `1 + 2 E + 2 E² ≤ (Δ + 1)² N²`, and
`allGraphUnitTimeLowerFraction N Δ ω ≤ allGraphUnitTimeSubtractedFraction N Δ E ω`. -/
def AveragedDissipatorAndVolterraTransferSpec : Prop :=
  (∀ M T : ℝ, 0 ≤ M → 0 ≤ T →
    1 ≤ volterraTransferFactor M T ∧ 0 < volterraTransferFactor M T) ∧
  (∀ α M T g_sq normSq : ℝ,
    0 ≤ M → 0 ≤ T →
    α ≤ volterraTransferFactor M T * g_sq →
    normSq = 1 - 2 * g_sq →
    normSq ≤ volterraNormSqUpperBound α M T) ∧
  (∀ (N : ℕ) (Δ E ω T : ℝ),
    1 < Δ → 0 ≤ E → 0 ≤ T →
    volterraNormSqUpperBound (averagedDissipatorCoercivityAlpha N Δ ω T) (2 * E) T =
      allGraphCoarseDecayUpperBound N Δ E ω T) ∧
  (∀ (N : ℕ) (Δ E ω : ℝ),
    3 ≤ N → 2 ≤ Δ → 0 ≤ E → E ≤ Δ * (N : ℝ) / 2 →
    (N : ℝ) / 3 ≤ (N : ℝ) - 2 ∧
    1 + 2 * E + 2 * E ^ 2 ≤ (Δ + 1) ^ 2 * (N : ℝ) ^ 2 ∧
    allGraphUnitTimeLowerFraction N Δ ω ≤
      allGraphUnitTimeSubtractedFraction N Δ E ω)

theorem averagedDissipatorAndVolterraTransferSpec_holds :
    AveragedDissipatorAndVolterraTransferSpec :=
  ⟨fun _ _ hM hT => volterraTransferFactor_pos hM hT,
   fun _ _ _ _ _ hM hT hα hnorm => volterra_observability_transfer hM hT hα hnorm,
   fun N _ _ _ _ hΔ hE hT => all_graph_coarse_decay_identity N hΔ hE hT,
   fun N _ _ _ hN hΔ hE0 hE => all_graph_unit_time_rate_lower_bound N hN hΔ hE0 hE⟩

/-- Literal specification of Propositions `prop:generic-observability-quadratic-loss` and
`prop:positive-edge-norm-nonmonotonicity`:
conjugate-radical eigenvalue identity and `O(α / M²)` upper bound, and strict positivity of
`(d₂ - d₄) ω² + R_ω` comparing `P_6` against two disjoint copies of `P_3`. -/
def GenericObservabilityAndNonmonotonicitySpec : Prop :=
  (∀ M h : ℝ, 0 < h → 2 * h ≤ M →
    -2 * genericObservabilityLambdaMinus M h =
      4 * h ^ 2 / (M + Real.sqrt (M ^ 2 - 4 * h ^ 2)) ∧
    -2 * genericObservabilityLambdaMinus M h ≤ 4 * h ^ 2 / M ∧
    4 * h ^ 2 / M = 8 * h ^ 2 * genericObservabilityAlpha M / M ^ 2) ∧
  (∀ d_2 d_4 ω R_ω : ℝ,
    d_4 < d_2 → ω ≠ 0 → |R_ω| < (d_2 - d_4) * ω ^ 2 →
    2 * pathThetaP3 d_2 d_4 - pathThetaP6 d_2 d_4 = 2 * (d_2 - d_4) ∧
    0 < 2 * pathThetaP3 d_2 d_4 - pathThetaP6 d_2 d_4 ∧
    (-(1 / 2 : ℝ) * pathThetaP6 d_2 d_4 * ω ^ 2) -
        2 * (-(1 / 2 : ℝ) * pathThetaP3 d_2 d_4 * ω ^ 2) =
      (d_2 - d_4) * ω ^ 2 ∧
    0 < (d_2 - d_4) * ω ^ 2 ∧
    0 < (d_2 - d_4) * ω ^ 2 + R_ω)

theorem genericObservabilityAndNonmonotonicitySpec_holds :
    GenericObservabilityAndNonmonotonicitySpec :=
  ⟨fun _ _ hh hM => generic_observability_quadratic_loss_bound hh hM,
   fun _ _ _ _ hd hω hR => positive_edge_norm_nonmonotonicity hd hω hR⟩

/-! ## Section 2: Concrete Numerical Consumers -/

/-- Concrete shrinking-time path benchmark consumer at `Δ = 2, Λ = 4, T = 1 / 16`:
`4 * (1 / 16)³ = 1 / 1024 ≤ 1 / (64 * 2²) = 1 / 256` and
`23 / 24 ≤ cubicColoringSurvivalLowerBound 2 4 (1 / 16) = 95 / 96`. -/
theorem concrete_shrinking_time_benchmark_consumer :
    cubicColoringSurvivalLowerBound 2 4 (1 / 16) = 95 / 96 ∧
    23 / 24 ≤ cubicColoringSurvivalLowerBound 2 4 (1 / 16) ∧
    (1 / 2 : ℝ) ^ 2 < cubicColoringSurvivalLowerBound 2 4 (1 / 16) := by
  have hwin := shrinking_time_certificate_window
    (Δ := 2) (Λ := 4) (T := 1 / 16) (by norm_num) (by norm_num)
  have heval : cubicColoringSurvivalLowerBound 2 4 (1 / 16) = 95 / 96 := by
    unfold cubicColoringSurvivalLowerBound
    norm_num
  exact ⟨heval, hwin.1, hwin.2.2⟩

/-- Concrete all-graph coarse decay consumer on the 4-vertex path `P_4`
(`N = 4, Δ = 2, E = 3, ω = 1 / 4, T = 1`):
`averagedDissipatorCoercivityAlpha 4 2 (1 / 4) 1 = 1 / 64`,
`allGraphCoarseDecayUpperBound 4 2 3 (1 / 4) 1 = 799 / 800`, and
`allGraphUnitTimeLowerFraction 4 2 (1 / 4) ≤ allGraphUnitTimeSubtractedFraction 4 2 3 (1 / 4)`. -/
theorem concrete_all_graph_coarse_decay_consumer :
    averagedDissipatorCoercivityAlpha 4 2 (1 / 4) 1 = 1 / 64 ∧
    volterraNormSqUpperBound (averagedDissipatorCoercivityAlpha 4 2 (1 / 4) 1) (2 * 3) 1 =
      allGraphCoarseDecayUpperBound 4 2 3 (1 / 4) 1 ∧
    allGraphCoarseDecayUpperBound 4 2 3 (1 / 4) 1 = 799 / 800 ∧
    allGraphUnitTimeLowerFraction 4 2 (1 / 4) ≤
      allGraphUnitTimeSubtractedFraction 4 2 3 (1 / 4) := by
  have hid := all_graph_coarse_decay_identity 4
    (Δ := 2) (E := 3) (ω := 1 / 4) (T := 1) (by norm_num) (by norm_num) (by norm_num)
  have hrate := (all_graph_unit_time_rate_lower_bound 4
    (Δ := 2) (E := 3) (ω := 1 / 4) (by decide) (by norm_num) (by norm_num) (by norm_num)).2.2
  refine ⟨?_, hid, ?_, hrate⟩
  · unfold averagedDissipatorCoercivityAlpha
    norm_num
  · unfold allGraphCoarseDecayUpperBound
    norm_num

/-- Concrete generic observability (`M = 10, h = 3`) and `P_6` vs `P_3^2` positive-edge
nonmonotonicity consumer (`d₂ = 1 / 2, d₄ = 1 / 8, ω = 1 / 4, R_ω = -1 / 64`):
`-2 * genericObservabilityLambdaMinus 10 3 = 2 ≤ 36 / 10` and
`0 < (1 / 2 - 1 / 8) * (1 / 4)² + (-1 / 64) = 1 / 128`. -/
theorem concrete_observability_and_nonmonotonicity_consumer :
    -2 * genericObservabilityLambdaMinus 10 3 ≤ 4 * (3 : ℝ) ^ 2 / 10 ∧
    4 * (3 : ℝ) ^ 2 / 10 = 8 * (3 : ℝ) ^ 2 * genericObservabilityAlpha 10 / 10 ^ 2 ∧
    2 * pathThetaP3 (1 / 2) (1 / 8) - pathThetaP6 (1 / 2) (1 / 8) = 3 / 4 ∧
    0 < ((1 / 2 : ℝ) - 1 / 8) * (1 / 4 : ℝ) ^ 2 + (-1 / 64 : ℝ) := by
  have hobs := generic_observability_quadratic_loss_bound
    (M := 10) (h := 3) (by norm_num) (by norm_num)
  have hnonmono := positive_edge_norm_nonmonotonicity
    (d_2 := 1 / 2) (d_4 := 1 / 8) (ω := 1 / 4) (R_ω := -1 / 64)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hobs.2.1, hobs.2.2, ?_, hnonmono.2.2.2.2⟩
  rw [hnonmono.1]
  norm_num

/-! ## Section 3: Axiom Audit -/

#print axioms cubic_coloring_survival_antiderivative_identity
#print axioms shrinking_time_certificate_window
#print axioms volterraTransferFactor_pos
#print axioms volterra_observability_transfer
#print axioms all_graph_coarse_decay_identity
#print axioms all_graph_unit_time_rate_lower_bound
#print axioms generic_observability_quadratic_loss_bound
#print axioms positive_edge_norm_nonmonotonicity
#print axioms cubicColoringSurvivalAndBenchmarkSpec_holds
#print axioms averagedDissipatorAndVolterraTransferSpec_holds
#print axioms genericObservabilityAndNonmonotonicitySpec_holds
#print axioms concrete_shrinking_time_benchmark_consumer
#print axioms concrete_all_graph_coarse_decay_consumer
#print axioms concrete_observability_and_nonmonotonicity_consumer

end QuantumAlgorithmResearchTests.LCHSOutputWindowScalingRegression

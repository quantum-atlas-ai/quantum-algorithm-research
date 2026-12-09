import QuantumAlgorithmResearch.LCHSCommutatorScaling.OutputWindowScalingModel
import Mathlib.Tactic
/-!
# Output-Window Scaling, Averaged Coercivity, and Volterra Observability Transfer Proofs

This module formalizes the results of
`output_window_scaling.tex`:

1. **Cubic Coloring Survival & Shrinking-Time Certificate Window**:
   - `cubic_coloring_survival_antiderivative_identity` and `shrinking_time_certificate_window`
     (Lemma `lem:cubic-coloring-survival` and Theorem `thm:critical-time-certificate-benchmark`).
2. **Averaged Dissipator Coercivity, Volterra Observability Transfer, and All-Graph Coarse Decay**:
   - `volterraTransferFactor_pos` and `volterra_observability_transfer`
     (Lemma `lem:volterra-observability-transfer`).
   - `all_graph_coarse_decay_identity` and `all_graph_unit_time_rate_lower_bound`
     (Proposition `prop:averaged-dissipator-coercivity` and Corollary `cor:all-graph-coarse-decay`).
3. **Generic Observability Quadratic-Loss Optimality & Positive-Edge Nonmonotonicity**:
   - `generic_observability_quadratic_loss_bound`
     (Proposition `prop:generic-observability-quadratic-loss`).
   - `positive_edge_norm_nonmonotonicity`
     (Proposition `prop:positive-edge-norm-nonmonotonicity`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.OutputWindowScaling

/-! ## Section 1: Cubic Coloring Survival & Shrinking-Time Certificate Window -/

/-- Exact antiderivative relation between the cut-energy bound
`E_D(t) ≤ cubicColoringEnergyBound Δ Λ t = 2 Δ² Λ t²` and the survival lower bound
`1 - 4 ∫_0^T (2 Δ² Λ t²) dt = cubicColoringSurvivalLowerBound Δ Λ T`
(`output_window_scaling.tex`, Lemma `lem:cubic-coloring-survival`, lines 36–37). -/
theorem cubic_coloring_survival_antiderivative_identity (Δ Λ T : ℝ) :
    4 * cubicColoringEnergyBound Δ Λ T = 8 * Δ ^ 2 * Λ * T ^ 2 ∧
    1 - 4 * ((1 / 3) * (2 * Δ ^ 2 * Λ * T ^ 3)) =
      cubicColoringSurvivalLowerBound Δ Λ T := by
  unfold cubicColoringEnergyBound cubicColoringSurvivalLowerBound
  constructor <;> ring

/-- Shrinking-time dyadic survival window (`output_window_scaling.tex`,
Theorem `thm:critical-time-certificate-benchmark`, lines 63–68):
under `0 < Δ` and `Λ * T ^ 3 ≤ 1 / (64 * Δ ^ 2)`, the cubic coloring survival lower bound
satisfies `23 / 24 ≤ cubicColoringSurvivalLowerBound Δ Λ T`, certifying `τ₀ = 1 / 2` via
`(1 / 2)² = 1 / 4 < 23 / 24 ≤ τ²`. -/
theorem shrinking_time_certificate_window {Δ Λ T : ℝ}
    (hΔ : 0 < Δ) (hΛT : Λ * T ^ 3 ≤ 1 / (64 * Δ ^ 2)) :
    23 / 24 ≤ cubicColoringSurvivalLowerBound Δ Λ T ∧
    (1 / 2 : ℝ) ^ 2 < 23 / 24 ∧
    (1 / 2 : ℝ) ^ 2 < cubicColoringSurvivalLowerBound Δ Λ T := by
  unfold cubicColoringSurvivalLowerBound
  have hΔ_ne : Δ ≠ 0 := hΔ.ne'
  have hmul :
      (8 / 3) * Δ ^ 2 * (Λ * T ^ 3) ≤
        (8 / 3) * Δ ^ 2 * (1 / (64 * Δ ^ 2)) :=
    mul_le_mul_of_nonneg_left hΛT (by positivity)
  have hrhs : (8 / 3) * Δ ^ 2 * (1 / (64 * Δ ^ 2)) = 1 / 24 := by
    field_simp [hΔ_ne]
    ring
  have hlhs : (8 / 3) * Δ ^ 2 * (Λ * T ^ 3) = (8 / 3) * Δ ^ 2 * Λ * T ^ 3 := by ring
  have h23 : 23 / 24 ≤ 1 - (8 / 3) * Δ ^ 2 * Λ * T ^ 3 := by linarith
  have hquarter : (1 / 2 : ℝ) ^ 2 < 23 / 24 := by norm_num
  exact ⟨h23, hquarter, hquarter.trans_le h23⟩

/-! ## Section 2: Averaged Dissipator Coercivity & Volterra Observability Transfer -/

/-- For `0 ≤ M` and `0 ≤ T`, the Volterra transfer denominator `volterraTransferFactor M T`
satisfies `1 ≤ volterraTransferFactor M T` and `0 < volterraTransferFactor M T`. -/
theorem volterraTransferFactor_pos {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) :
    1 ≤ volterraTransferFactor M T ∧
    0 < volterraTransferFactor M T := by
  unfold volterraTransferFactor
  have hMT : 0 ≤ M * T := mul_nonneg hM hT
  have h1 : 1 ≤ 1 + M * T + (M * T) ^ 2 / 2 := by nlinarith [sq_nonneg (M * T)]
  exact ⟨h1, lt_of_lt_of_le one_pos h1⟩

/-- Lemma `lem:volterra-observability-transfer` (`output_window_scaling.tex`,
Eq. `eq:volterra-observability-transfer`, lines 364–398):
if `0 ≤ M`, `0 ≤ T`, the Volterra energy inequality
`α ≤ volterraTransferFactor M T * g_sq` holds, and the exact trajectory norm loss is
`normSq = 1 - 2 * g_sq`, then `normSq ≤ volterraNormSqUpperBound α M T`. -/
theorem volterra_observability_transfer {α M T g_sq normSq : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hα : α ≤ volterraTransferFactor M T * g_sq)
    (hnorm : normSq = 1 - 2 * g_sq) :
    normSq ≤ volterraNormSqUpperBound α M T := by
  have hV_pos : 0 < volterraTransferFactor M T := (volterraTransferFactor_pos hM hT).2
  have hdiv : 2 * α / volterraTransferFactor M T ≤ 2 * g_sq := by
    rw [div_le_iff₀ hV_pos]
    linarith
  unfold volterraNormSqUpperBound
  linarith

/-- Substitution of `M = 2 E` and `α = averagedDissipatorCoercivityAlpha N Δ ω T` into
`volterraNormSqUpperBound` yields `allGraphCoarseDecayUpperBound N Δ E ω T` identically
(`output_window_scaling.tex`, Corollary `cor:all-graph-coarse-decay`,
Eq. `eq:all-graph-coarse-decay`). -/
theorem all_graph_coarse_decay_identity (N : ℕ) {Δ E ω T : ℝ}
    (hΔ : 1 < Δ) (hE : 0 ≤ E) (hT : 0 ≤ T) :
    volterraNormSqUpperBound (averagedDissipatorCoercivityAlpha N Δ ω T) (2 * E) T =
      allGraphCoarseDecayUpperBound N Δ E ω T := by
  unfold volterraNormSqUpperBound averagedDissipatorCoercivityAlpha
    volterraTransferFactor allGraphCoarseDecayUpperBound
  have hΔ1 : Δ - 1 ≠ 0 := by linarith
  have hET : 0 ≤ E * T := mul_nonneg hE hT
  have hquad : 1 + 2 * E * T + 2 * E ^ 2 * T ^ 2 ≠ 0 := by positivity
  have hquad' : 1 + 2 * E * T + (2 * E * T) ^ 2 / 2 ≠ 0 := by positivity
  field_simp [hΔ1, hquad, hquad']
  ring

/-- Unit-time coarse decay lower-bound inequalities (`output_window_scaling.tex`,
Corollary `cor:all-graph-coarse-decay`, lines 422–425):
for `N ≥ 3`, `Δ ≥ 2`, and `0 ≤ E ≤ Δ N / 2`:
1. `N / 3 ≤ N - 2`,
2. `1 + 2 E + 2 E² ≤ (Δ + 1)² N²`, and
3. `allGraphUnitTimeLowerFraction N Δ ω ≤ allGraphUnitTimeSubtractedFraction N Δ E ω`. -/
theorem all_graph_unit_time_rate_lower_bound (N : ℕ) {Δ E ω : ℝ}
    (hN : 3 ≤ N) (hΔ : 2 ≤ Δ) (hE0 : 0 ≤ E) (hE : E ≤ Δ * (N : ℝ) / 2) :
    (N : ℝ) / 3 ≤ (N : ℝ) - 2 ∧
    1 + 2 * E + 2 * E ^ 2 ≤ (Δ + 1) ^ 2 * (N : ℝ) ^ 2 ∧
    allGraphUnitTimeLowerFraction N Δ ω ≤
      allGraphUnitTimeSubtractedFraction N Δ E ω := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_third : (N : ℝ) / 3 ≤ (N : ℝ) - 2 := by linarith
  have h2E : 2 * E ≤ Δ * (N : ℝ) := by linarith
  have hE_sq : E ^ 2 ≤ (Δ * (N : ℝ) / 2) ^ 2 :=
    pow_le_pow_left₀ hE0 hE 2
  have hquad_le : 1 + 2 * E + 2 * E ^ 2 ≤ (Δ + 1) ^ 2 * (N : ℝ) ^ 2 := by
    have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hΔN_le : Δ * (N : ℝ) ≤ Δ * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hN_sq (by linarith)
    nlinarith [sq_nonneg (Δ * (N : ℝ))]
  have hfrac :
      allGraphUnitTimeLowerFraction N Δ ω ≤
        allGraphUnitTimeSubtractedFraction N Δ E ω := by
    unfold allGraphUnitTimeLowerFraction allGraphUnitTimeSubtractedFraction
    have hΔ1_pos : 0 < Δ - 1 := by linarith
    have hden1_pos : 0 < 12 * (Δ - 1) * (Δ + 1) ^ 2 * (N : ℝ) := by positivity
    have hden2_pos : 0 < 4 * (Δ - 1) * (1 + 2 * E + 2 * E ^ 2) := by positivity
    rw [div_le_div_iff₀ hden1_pos hden2_pos]
    have hω2 : 0 ≤ ω ^ 2 := sq_nonneg ω
    have hcore :
        4 * (Δ - 1) * (1 + 2 * E + 2 * E ^ 2) ≤
          ((N : ℝ) - 2) * (12 * (Δ - 1) * (Δ + 1) ^ 2 * (N : ℝ)) := by
      calc
        4 * (Δ - 1) * (1 + 2 * E + 2 * E ^ 2)
          ≤ 4 * (Δ - 1) * ((Δ + 1) ^ 2 * (N : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left hquad_le (by positivity)
        _ = ((N : ℝ) / 3) * (12 * (Δ - 1) * (Δ + 1) ^ 2 * (N : ℝ)) := by ring
        _ ≤ ((N : ℝ) - 2) * (12 * (Δ - 1) * (Δ + 1) ^ 2 * (N : ℝ)) := by
            apply mul_le_mul_of_nonneg_right hN_third (by positivity)
    calc
      ω ^ 2 * (4 * (Δ - 1) * (1 + 2 * E + 2 * E ^ 2))
        ≤ ω ^ 2 * (((N : ℝ) - 2) * (12 * (Δ - 1) * (Δ + 1) ^ 2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hcore hω2
      _ = ((N : ℝ) - 2) * ω ^ 2 * (12 * (Δ - 1) * (Δ + 1) ^ 2 * (N : ℝ)) := by ring
  exact ⟨hN_third, hquad_le, hfrac⟩

/-! ## Section 3: Generic Observability Quadratic-Loss & Positive-Edge Nonmonotonicity -/

/-- Proposition `prop:generic-observability-quadratic-loss`
(`output_window_scaling.tex`, lines 437–461):
for `0 < h` and `2 * h ≤ M` (e.g., `h = π` and `M ≥ 2 π`), the dominant eigenvalue
`λ_-(M, h) = genericObservabilityLambdaMinus M h` and averaged coercivity constant
`α = genericObservabilityAlpha M = M / 2` satisfy:
1. `-2 * λ_-(M, h) = 4 * h² / (M + √(M² - 4 h²))`,
2. `-2 * λ_-(M, h) ≤ 4 * h² / M`, and
3. `4 * h² / M = 8 * h² * α / M²` (demonstrating the optimal `O(α / M²)` scaling). -/
theorem generic_observability_quadratic_loss_bound {M h : ℝ}
    (hh : 0 < h) (hM : 2 * h ≤ M) :
    -2 * genericObservabilityLambdaMinus M h =
      4 * h ^ 2 / (M + Real.sqrt (M ^ 2 - 4 * h ^ 2)) ∧
    -2 * genericObservabilityLambdaMinus M h ≤ 4 * h ^ 2 / M ∧
    4 * h ^ 2 / M = 8 * h ^ 2 * genericObservabilityAlpha M / M ^ 2 := by
  have hM_pos : 0 < M := by linarith
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hdisc : 0 ≤ M ^ 2 - 4 * h ^ 2 := by nlinarith
  have hsq : (Real.sqrt (M ^ 2 - 4 * h ^ 2)) ^ 2 = M ^ 2 - 4 * h ^ 2 :=
    Real.sq_sqrt hdisc
  have hsum_pos : 0 < M + Real.sqrt (M ^ 2 - 4 * h ^ 2) := by positivity
  have hconj :
      -2 * genericObservabilityLambdaMinus M h =
        4 * h ^ 2 / (M + Real.sqrt (M ^ 2 - 4 * h ^ 2)) := by
    unfold genericObservabilityLambdaMinus
    rw [eq_div_iff hsum_pos.ne']
    calc
      -2 * ((-M + Real.sqrt (M ^ 2 - 4 * h ^ 2)) / 2) *
          (M + Real.sqrt (M ^ 2 - 4 * h ^ 2))
        = M ^ 2 - (Real.sqrt (M ^ 2 - 4 * h ^ 2)) ^ 2 := by ring
      _ = 4 * h ^ 2 := by linarith
  have hle : -2 * genericObservabilityLambdaMinus M h ≤ 4 * h ^ 2 / M := by
    rw [hconj]
    have hM_le_sum : M ≤ M + Real.sqrt (M ^ 2 - 4 * h ^ 2) := by
      linarith [Real.sqrt_nonneg (M ^ 2 - 4 * h ^ 2)]
    exact div_le_div_of_nonneg_left (by positivity) hM_pos hM_le_sum
  have halpha : 4 * h ^ 2 / M = 8 * h ^ 2 * genericObservabilityAlpha M / M ^ 2 := by
    unfold genericObservabilityAlpha
    field_simp [hM_ne]
    ring
  exact ⟨hconj, hle, halpha⟩

/-- Proposition `prop:positive-edge-norm-nonmonotonicity`
(`output_window_scaling.tex`, lines 469–492):
comparing `P_6` (obtained by adding one positive dissipative edge between two disjoint `P_3`
paths) against two copies of `P_3`:
1. `2 * Θ_{P_3}(d₂, d₄) - Θ_{P_6}(d₂, d₄) = 2 * (d₂ - d₄)`,
2. when `d₄ < d₂`, `0 < 2 * Θ_{P_3}(d₂, d₄) - Θ_{P_6}(d₂, d₄)`,
3. the quadratic log-norm difference
   `(-(1 / 2) Θ_{P_6}(d₂, d₄) ω²) - 2 * (-(1 / 2) Θ_{P_3}(d₂, d₄) ω²)` equals `(d₂ - d₄) ω²`, and
4. for any nonzero `ω` and cubic remainder `|R_ω| < (d₂ - d₄) ω²`,
   `0 < (d₂ - d₄) ω² + R_ω`. -/
theorem positive_edge_norm_nonmonotonicity {d_2 d_4 ω R_ω : ℝ}
    (hd : d_4 < d_2) (hω : ω ≠ 0) (hR : |R_ω| < (d_2 - d_4) * ω ^ 2) :
    2 * pathThetaP3 d_2 d_4 - pathThetaP6 d_2 d_4 = 2 * (d_2 - d_4) ∧
    0 < 2 * pathThetaP3 d_2 d_4 - pathThetaP6 d_2 d_4 ∧
    (-(1 / 2 : ℝ) * pathThetaP6 d_2 d_4 * ω ^ 2) -
        2 * (-(1 / 2 : ℝ) * pathThetaP3 d_2 d_4 * ω ^ 2) =
      (d_2 - d_4) * ω ^ 2 ∧
    0 < (d_2 - d_4) * ω ^ 2 ∧
    0 < (d_2 - d_4) * ω ^ 2 + R_ω := by
  unfold pathThetaP3 pathThetaP6
  have hdiff : 2 * (2 * d_2 + d_4) - (2 * d_2 + 4 * d_4) = 2 * (d_2 - d_4) := by ring
  have hpos_diff : 0 < 2 * (2 * d_2 + d_4) - (2 * d_2 + 4 * d_4) := by linarith
  have hquad :
      (-(1 / 2 : ℝ) * (2 * d_2 + 4 * d_4) * ω ^ 2) -
          2 * (-(1 / 2 : ℝ) * (2 * d_2 + d_4) * ω ^ 2) =
        (d_2 - d_4) * ω ^ 2 := by ring
  have hd_pos : 0 < d_2 - d_4 := sub_pos.mpr hd
  have hω2_pos : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  have hterm_pos : 0 < (d_2 - d_4) * ω ^ 2 := mul_pos hd_pos hω2_pos
  have hR_low : -((d_2 - d_4) * ω ^ 2) < R_ω := (abs_lt.mp hR).1
  exact ⟨hdiff, hpos_diff, hquad, hterm_pos, by linarith⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.OutputWindowScaling

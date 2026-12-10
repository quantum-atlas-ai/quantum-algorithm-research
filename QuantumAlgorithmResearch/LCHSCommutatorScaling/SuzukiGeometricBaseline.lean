import QuantumAlgorithmResearch.LCHSCommutatorScaling.SuzukiGeometricBaselineModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Commutator-Sensitive Suzuki Compositions and Geometric Patching

This module proves the Suzuki variation majorant and stage-product identities, the rational step
recursion inequality, the disk transport seed and commutator-sensitive step bounds, the local
unitary increment adjoint-Taylor tail and telescoping bounds, the local MPF step and combined node
error bounds, and the four-part patched graph-state error budget from
`suzuki_commutator.tex`
and
`geometric_patching.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.SuzukiGeometricBaseline

/-! ## Section 1: Commutator-Sensitive Pure Suzuki Compositions (`suzuki_commutator.tex`) -/

/-- Base value, lower bound `1 ≤ D̄_s`, and exact product identity
`L_s D̄_s = (3 / 2) (s + 1) (25 / 3)^(s - 1)` for the rational Suzuki variation majorant
(`suzuki_commutator.tex`, Lemma `lem:suzuki-variation`, Eq. `eq:suzuki-variation`, lines 15–19). -/
theorem suzuki_variation_majorant_and_product_identities
    {s : ℕ} (hs : 1 ≤ s) :
    suzukiVariationMajorant 1 = 1 ∧
      1 ≤ suzukiVariationMajorant s ∧
      suzukiStageCount s * suzukiVariationMajorant s = suzukiStageVariationProduct s := by
  have h_base : suzukiVariationMajorant 1 = 1 := by
    unfold suzukiVariationMajorant; norm_num
  have hs_R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h_pow_ge_one : (1 : ℝ) ≤ (5 / 3 : ℝ) ^ (s - 1) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5 / 3)
  have h_ge_one : 1 ≤ suzukiVariationMajorant s := by
    unfold suzukiVariationMajorant
    nlinarith
  have h_prod : suzukiStageCount s * suzukiVariationMajorant s = suzukiStageVariationProduct s := by
    unfold suzukiStageCount suzukiVariationMajorant suzukiStageVariationProduct
    have h_pow_mul :
        (5 : ℝ) ^ (s - 1) * (5 / 3 : ℝ) ^ (s - 1) = (25 / 3 : ℝ) ^ (s - 1) := by
      rw [← mul_pow]
      norm_num
    calc
      3 * (5 : ℝ) ^ (s - 1) * (((s : ℝ) + 1) / 2 * (5 / 3 : ℝ) ^ (s - 1))
        = (3 / 2 : ℝ) * ((s : ℝ) + 1) * ((5 : ℝ) ^ (s - 1) * (5 / 3 : ℝ) ^ (s - 1)) := by ring
      _ = (3 / 2 : ℝ) * ((s : ℝ) + 1) * (25 / 3 : ℝ) ^ (s - 1) := by rw [h_pow_mul]
  exact ⟨h_base, h_ge_one, h_prod⟩

/-- Elementary rational step inequality `(5 n + 2) / (3 n - 2) ≤ (5 / 3) ((n + 3) / (n + 1))`
for `n = 2 j - 1 ≥ 3` (`j ≥ 2`), which reduces to `14 n - 36 ≥ 0` in the proof of
Lemma `lem:suzuki-variation` (`suzuki_commutator.tex`, lines 29–32). -/
theorem suzuki_step_recursion_factor_bound
    {n : ℝ} (hn : 3 ≤ n) :
    (5 * n + 2) / (3 * n - 2) ≤ (5 / 3) * ((n + 3) / (n + 1)) := by
  have h_denom1 : 0 < 3 * n - 2 := by linarith
  have h_denom2 : 0 < 3 * (n + 1) := by linarith
  have h_rhs_eq : (5 / 3) * ((n + 3) / (n + 1)) = (5 * (n + 3)) / (3 * (n + 1)) :=
    div_mul_div_comm 5 3 (n + 3) (n + 1)
  rw [h_rhs_eq, div_le_div_iff₀ h_denom1 h_denom2]
  have h_diff :
      (5 * (n + 3)) * (3 * n - 2) - (5 * n + 2) * (3 * (n + 1)) = 14 * n - 36 := by
    ring
  linarith

/-- Disk transport seed bound, commutator-sensitive step nonnegativity, and finite implementation
rounding budget in Theorem `thm:suzuki-commutator` (`suzuki_commutator.tex`, lines 41–44, 75–80,
and 175–178):
1. On `32 q g |z| D ≤ 1` with `0 ≤ d_budget` and `0 ≤ D`,
   `suzukiDiskTransportSeedBound d_budget D q g abs_z ≤ (9 / 8) d_budget D ≤ 2 d_budget D`.
2. `0 ≤ suzukiCommutatorStepBound d_budget D_bar h q g s` and it vanishes at `h = 0`.
3. When `δ_sim ≤ η / 128` and `stage_round_err ≤ η / 128` (`0 < η`),
   `suzukiIdealAndRoundingSum δ_sim stage_round_err ≤ η / 64 < η / 2`. -/
theorem suzuki_disk_transport_and_commutator_step_bounds
    {d_budget D D_bar q g abs_z h δ_sim stage_round_err η : ℝ} (s : ℕ)
    (hd : 0 ≤ d_budget) (hD : 0 ≤ D) (hD_bar : 0 ≤ D_bar)
    (hq : 0 ≤ q) (hg : 0 ≤ g)
    (h_disk : 32 * q * g * abs_z * D ≤ 1)
    (hη : 0 < η)
    (h_sim : δ_sim ≤ η / 128)
    (h_round : stage_round_err ≤ η / 128) :
    (suzukiDiskTransportSeedBound d_budget D q g abs_z ≤ (9 / 8) * d_budget * D ∧
      (9 / 8) * d_budget * D ≤ 2 * d_budget * D) ∧
      (0 ≤ suzukiCommutatorStepBound d_budget D_bar h q g s ∧
        suzukiCommutatorStepBound d_budget D_bar 0 q g s = 0) ∧
      (suzukiIdealAndRoundingSum δ_sim stage_round_err ≤ η / 64 ∧
        η / 64 < η / 2 ∧
        suzukiIdealAndRoundingSum δ_sim stage_round_err < η / 2) := by
  unfold suzukiDiskTransportSeedBound suzukiCommutatorStepBound suzukiIdealAndRoundingSum
  have h_quad : 32 * q * g * abs_z * D ^ 2 ≤ D := by
    have h_eq : 32 * q * g * abs_z * D ^ 2 = (32 * q * g * abs_z * D) * D := by ring
    rw [h_eq]
    calc
      (32 * q * g * abs_z * D) * D ≤ 1 * D := mul_le_mul_of_nonneg_right h_disk hD
      _ = D := one_mul D
  have h_seed :
      (d_budget / 8) * (8 * D + 32 * q * g * abs_z * D ^ 2) ≤ (9 / 8) * d_budget * D := by
    have h_inner : 8 * D + 32 * q * g * abs_z * D ^ 2 ≤ 9 * D := by linarith
    have h_mul := mul_le_mul_of_nonneg_left h_inner (by positivity : 0 ≤ d_budget / 8)
    linarith
  have h_seed2 : (9 / 8) * d_budget * D ≤ 2 * d_budget * D := by
    nlinarith
  have h_step_nonneg :
      0 ≤ (2 * d_budget * D_bar / (2 * (s : ℝ) + 1)) * |h| ^ (2 * s + 1) *
        (32 * q * g * D_bar) ^ (2 * s - 2) := by
    positivity
  have h_step_zero :
      (2 * d_budget * D_bar / (2 * (s : ℝ) + 1)) * |(0 : ℝ)| ^ (2 * s + 1) *
        (32 * q * g * D_bar) ^ (2 * s - 2) = 0 := by
    simp [zero_pow (by omega : 2 * s + 1 ≠ 0)]
  refine ⟨⟨h_seed, h_seed2⟩, ⟨h_step_nonneg, h_step_zero⟩, ⟨by linarith, by linarith, by linarith⟩⟩

/-! ## Section 2: Local Unitary Increments & Geometric Patching (`geometric_patching.tex`) -/

/-- Adjoint Taylor tail bound, single increment integral bound `4⁻ℓ / (3 q)`, and `a N`-increment
telescoping bound `≤ δ / (12 q)` in Lemma `lem:local-increments`
(`geometric_patching.tex`, Eq. `eq:patch-parameters` and lines 34–63). -/
theorem local_increments_tail_and_telescoping_bounds
    {g_star q s t δ : ℝ} (a N ℓ : ℕ)
    (hg : 0 ≤ g_star) (hq : 0 < q) (hs0 : 0 ≤ s) (hst : s ≤ t)
    (ht_quarter : 2 * q * g_star * t ≤ 1 / 4)
    (hδ : 0 < δ)
    (h_four_ell : 4 * (a : ℝ) * (N : ℝ) / δ ≤ (4 : ℝ) ^ ℓ) :
    (0 ≤ 2 * q * g_star * s ∧ 2 * q * g_star * s ≤ 1 / 4) ∧
      patchedAdjointTaylorTail g_star q s ℓ ≤ patchedAdjointQuarterMajorant g_star ℓ ∧
      patchedAdjointQuarterMajorant g_star ℓ * t ≤ patchedSingleIncrementBound q ℓ ∧
      (a : ℝ) * (N : ℝ) * patchedSingleIncrementBound q ℓ ≤ δ / (12 * q) := by
  unfold patchedAdjointTaylorTail patchedAdjointQuarterMajorant patchedSingleIncrementBound
  have h_2qg_nonneg : 0 ≤ 2 * q * g_star := by positivity
  have hs_nonneg : 0 ≤ 2 * q * g_star * s := by positivity
  have hs_le_t : 2 * q * g_star * s ≤ 2 * q * g_star * t :=
    mul_le_mul_of_nonneg_left hst h_2qg_nonneg
  have hs_quarter : 2 * q * g_star * s ≤ 1 / 4 := le_trans hs_le_t ht_quarter
  have h_denom_pos : 0 < 1 - 2 * q * g_star * s := by linarith
  have h_denom_ge : 3 / 4 ≤ 1 - 2 * q * g_star * s := by linarith
  have h_pow_le : (2 * q * g_star * s) ^ ℓ ≤ (4 : ℝ)⁻¹ ^ ℓ :=
    pow_le_pow_left₀ hs_nonneg (by linarith) ℓ
  have h_num_le : 2 * g_star * (2 * q * g_star * s) ^ ℓ ≤ 2 * g_star * (4 : ℝ)⁻¹ ^ ℓ :=
    mul_le_mul_of_nonneg_left h_pow_le (by positivity)
  have h_tail_le :
      2 * g_star * (2 * q * g_star * s) ^ ℓ / (1 - 2 * q * g_star * s) ≤
        (8 / 3) * g_star * (4 : ℝ)⁻¹ ^ ℓ := by
    rw [div_le_iff₀ h_denom_pos]
    calc
      2 * g_star * (2 * q * g_star * s) ^ ℓ
        ≤ 2 * g_star * (4 : ℝ)⁻¹ ^ ℓ := h_num_le
      _ = ((8 / 3) * g_star * (4 : ℝ)⁻¹ ^ ℓ) * (3 / 4) := by ring
      _ ≤ ((8 / 3) * g_star * (4 : ℝ)⁻¹ ^ ℓ) * (1 - 2 * q * g_star * s) :=
        mul_le_mul_of_nonneg_left h_denom_ge (by positivity)
  have h_gt_le : g_star * t ≤ 1 / (8 * q) := by
    rw [le_div_iff₀ (by positivity : 0 < 8 * q)]
    linarith
  have h_int_le :
      (8 / 3) * g_star * (4 : ℝ)⁻¹ ^ ℓ * t ≤ (4 : ℝ)⁻¹ ^ ℓ / (3 * q) := by
    have h_step :
        (8 / 3) * (4 : ℝ)⁻¹ ^ ℓ * (g_star * t) ≤ (8 / 3) * (4 : ℝ)⁻¹ ^ ℓ * (1 / (8 * q)) :=
      mul_le_mul_of_nonneg_left h_gt_le (by positivity)
    calc
      (8 / 3) * g_star * (4 : ℝ)⁻¹ ^ ℓ * t
        = (8 / 3) * (4 : ℝ)⁻¹ ^ ℓ * (g_star * t) := by ring
      _ ≤ (8 / 3) * (4 : ℝ)⁻¹ ^ ℓ * (1 / (8 * q)) := h_step
      _ = (4 : ℝ)⁻¹ ^ ℓ / (3 * q) := by ring
  have h_four_mul : 4 * (a : ℝ) * (N : ℝ) ≤ (4 : ℝ) ^ ℓ * δ :=
    (div_le_iff₀ hδ).mp h_four_ell
  have h_four_cancel : (4 : ℝ) ^ ℓ * (4 : ℝ)⁻¹ ^ ℓ = 1 := by
    rw [← mul_pow]
    norm_num
  have h_aN_pow : (a : ℝ) * (N : ℝ) * (4 : ℝ)⁻¹ ^ ℓ ≤ δ / 4 := by
    have h_scaled :
        (4 * (a : ℝ) * (N : ℝ)) * (4 : ℝ)⁻¹ ^ ℓ ≤ ((4 : ℝ) ^ ℓ * δ) * (4 : ℝ)⁻¹ ^ ℓ :=
      mul_le_mul_of_nonneg_right h_four_mul (by positivity)
    have h_rhs : ((4 : ℝ) ^ ℓ * δ) * (4 : ℝ)⁻¹ ^ ℓ = δ := by
      calc
        ((4 : ℝ) ^ ℓ * δ) * (4 : ℝ)⁻¹ ^ ℓ = ((4 : ℝ) ^ ℓ * (4 : ℝ)⁻¹ ^ ℓ) * δ := by ring
        _ = 1 * δ := by rw [h_four_cancel]
        _ = δ := one_mul δ
    linarith
  have h_tele :
      (a : ℝ) * (N : ℝ) * ((4 : ℝ)⁻¹ ^ ℓ / (3 * q)) ≤ δ / (12 * q) := by
    have h_div3q :
        ((a : ℝ) * (N : ℝ) * (4 : ℝ)⁻¹ ^ ℓ) / (3 * q) ≤ (δ / 4) / (3 * q) :=
      div_le_div_of_nonneg_right h_aN_pow (by positivity)
    calc
      (a : ℝ) * (N : ℝ) * ((4 : ℝ)⁻¹ ^ ℓ / (3 * q))
        = ((a : ℝ) * (N : ℝ) * (4 : ℝ)⁻¹ ^ ℓ) / (3 * q) := by ring
      _ ≤ (δ / 4) / (3 * q) := h_div3q
      _ = δ / (12 * q) := by ring
  exact ⟨⟨hs_nonneg, hs_quarter⟩, h_tail_le, h_int_le, h_tele⟩

/-- Local MPF step bound `6 (6 m + 1) 8⁻(2 m + 1) ≤ 6 m 4⁻ᵐ`, single-exponential error bound
`6 m B 4⁻ᵐ ≤ 3 δ / (64 a N)`, and combined uniform node error bound
`patchedCombinedNodeError twoAN_local_err geom_err ≤ (13 / 96) δ < δ` in
Proposition `prop:patched-mpf-word` (`geometric_patching.tex`, lines 92–102). -/
theorem patched_mpf_step_and_combined_node_bounds
    {m B a N : ℕ} {δ twoAN_local_err geom_err : ℝ}
    (hm : 1 ≤ m) (ha : 1 ≤ a) (hN : 1 ≤ N) (hδ : 0 < δ)
    (hm_pow : (m : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ 1)
    (h_two_m : 128 * (B : ℝ) * (a : ℝ) * (N : ℝ) / δ ≤ (2 : ℝ) ^ m)
    (h_local : twoAN_local_err ≤ (3 / 32) * δ)
    (h_geom : geom_err ≤ δ / 24) :
    patchedLocalMPFRawStepBound m ≤ 6 * (m : ℝ) * (4 : ℝ)⁻¹ ^ m ∧
      patchedLocalMPFMajorant m B ≤ 3 * δ / (64 * (a : ℝ) * (N : ℝ)) ∧
      patchedCombinedNodeError twoAN_local_err geom_err ≤ (13 / 96) * δ ∧
      (13 / 96) * δ < δ ∧
      patchedCombinedNodeError twoAN_local_err geom_err < δ := by
  unfold patchedLocalMPFRawStepBound patchedLocalMPFMajorant patchedCombinedNodeError
  have hm_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h_eight_split : (8 : ℝ)⁻¹ ^ (2 * m + 1) = (1 / 8 : ℝ) * (1 / 64 : ℝ) ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  have h_64_le_4 : (1 / 64 : ℝ) ^ m ≤ (4 : ℝ)⁻¹ ^ m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h_raw_le :
      6 * (6 * (m : ℝ) + 1) * (8 : ℝ)⁻¹ ^ (2 * m + 1) ≤ 6 * (m : ℝ) * (4 : ℝ)⁻¹ ^ m := by
    rw [h_eight_split]
    have h_coeff : 6 * (6 * (m : ℝ) + 1) * (1 / 8 : ℝ) ≤ 6 * (m : ℝ) := by linarith
    calc
      6 * (6 * (m : ℝ) + 1) * ((1 / 8 : ℝ) * (1 / 64 : ℝ) ^ m)
        = (6 * (6 * (m : ℝ) + 1) * (1 / 8 : ℝ)) * (1 / 64 : ℝ) ^ m := by ring
      _ ≤ (6 * (m : ℝ)) * (1 / 64 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right h_coeff (by positivity)
      _ ≤ (6 * (m : ℝ)) * (4 : ℝ)⁻¹ ^ m :=
        mul_le_mul_of_nonneg_left h_64_le_4 (by positivity)
  have h_four_split : (4 : ℝ)⁻¹ ^ m = (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ m := by
    rw [← mul_pow]
    norm_num
  have h_maj_step1 :
      6 * (m : ℝ) * (B : ℝ) * (4 : ℝ)⁻¹ ^ m ≤ 6 * (B : ℝ) * (2 : ℝ)⁻¹ ^ m := by
    rw [h_four_split]
    have h_prod :
        6 * (B : ℝ) * ((m : ℝ) * (2 : ℝ)⁻¹ ^ m) * (2 : ℝ)⁻¹ ^ m ≤
          6 * (B : ℝ) * 1 * (2 : ℝ)⁻¹ ^ m := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm_pow (by positivity)) (by positivity)
    linarith
  have h_two_mul : 128 * (B : ℝ) * (a : ℝ) * (N : ℝ) ≤ (2 : ℝ) ^ m * δ :=
    (div_le_iff₀ hδ).mp h_two_m
  have h_two_cancel : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have h_B_pow :
      (128 * (a : ℝ) * (N : ℝ)) * ((B : ℝ) * (2 : ℝ)⁻¹ ^ m) ≤ δ := by
    have h_scaled :
        (128 * (B : ℝ) * (a : ℝ) * (N : ℝ)) * (2 : ℝ)⁻¹ ^ m ≤
          ((2 : ℝ) ^ m * δ) * (2 : ℝ)⁻¹ ^ m :=
      mul_le_mul_of_nonneg_right h_two_mul (by positivity)
    have h_rhs : ((2 : ℝ) ^ m * δ) * (2 : ℝ)⁻¹ ^ m = δ := by
      calc
        ((2 : ℝ) ^ m * δ) * (2 : ℝ)⁻¹ ^ m = ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m) * δ := by ring
        _ = 1 * δ := by rw [h_two_cancel]
        _ = δ := one_mul δ
    linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h_maj_step2 :
      6 * (B : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ 3 * δ / (64 * (a : ℝ) * (N : ℝ)) := by
    rw [le_div_iff₀ (by positivity : 0 < 64 * (a : ℝ) * (N : ℝ))]
    linarith
  refine ⟨h_raw_le, le_trans h_maj_step1 h_maj_step2, by linarith, by linarith, by linarith⟩

/-- Four-part scaled block error budget in Theorem `thm:patched-graph-state`
(`geometric_patching.tex`, lines 148–163):
combining weighted node error `< η / 4`, Gaussian grid error `≤ η`, threshold-row error `≤ η`, and
projective word synthesis error `≤ η` gives total error `< (13 / 4) η < 4 η` for `0 < η`. -/
theorem patched_graph_state_four_part_error_budget
    {η weighted_node_err grid_err row_err synth_err : ℝ}
    (hη : 0 < η)
    (h_node : weighted_node_err < η / 4)
    (h_grid : grid_err ≤ η)
    (h_row : row_err ≤ η)
    (h_synth : synth_err ≤ η) :
    patchedFourPartBlockError weighted_node_err grid_err row_err synth_err < (13 / 4) * η ∧
      (13 / 4) * η < 4 * η ∧
      patchedFourPartBlockError weighted_node_err grid_err row_err synth_err < 4 * η := by
  unfold patchedFourPartBlockError
  refine ⟨by linarith, by linarith, by linarith⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.SuzukiGeometricBaseline

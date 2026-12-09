import QuantumAlgorithmResearch.LCHSCommutatorScaling.InteractionStarPatchingModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Weak-Coupling Interaction-Picture Star Patching

This module formalizes the interaction-picture star commutator expansion ratio and geometric tail
cutoff, static local increment MPF error budget, four-part finite state-preparation error budget,
and explicit dyadic weak-coupling bracket from
Theorem `thm:interaction-star-cutoff`, Theorem `thm:interaction-finite-state`, and
Corollary `cor:weak-coupling-bounded-degree` of
`interaction_star_patching.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.InteractionStarPatching

/-! ## Section 1: Interaction-Picture Star Parameters & Geometric Tail Cutoff -/

/-- The complete-star support size `q' = Δ + 1` is strictly positive for any maximum degree `Δ`
(`interaction_star_patching.tex`, line 16). -/
theorem starSupportSize_pos (Δ : ℕ) : 0 < starSupportSize Δ := by
  unfold starSupportSize
  omega

/-- For `0 ≤ ω`, `0 ≤ T`, `1 ≤ a`, and `8 q' g' T ≤ a` (corresponding to
`a = max{1, ⌈8 q' g' T⌉}` in Eq. `eq:interaction-star-parameters`, line 31), the slice expansion
ratio `χ = 2 q' g' t` satisfies `0 ≤ χ ≤ 1 / 4`. -/
theorem starExpansionRatio_le_quarter
    {Δ a : ℕ} {ω T : ℝ}
    (hω : 0 ≤ ω) (hT : 0 ≤ T) (ha : 1 ≤ a)
    (ha_bound : 8 * (starSupportSize Δ : ℝ) * perSiteStarStrength Δ ω * T ≤ (a : ℝ)) :
    0 ≤ starExpansionRatio Δ ω T a ∧
      starExpansionRatio Δ ω T a ≤ 1 / 4 := by
  unfold starExpansionRatio sliceTime perSiteStarStrength at *
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have h_nonneg :
      0 ≤ 2 * (starSupportSize Δ : ℝ) * ((starSupportSize Δ : ℝ) * ω) * (T / (a : ℝ)) := by
    positivity
  have h_eq :
      2 * (starSupportSize Δ : ℝ) * ((starSupportSize Δ : ℝ) * ω) * (T / (a : ℝ)) =
        (2 * (starSupportSize Δ : ℝ) * ((starSupportSize Δ : ℝ) * ω) * T) / (a : ℝ) := by
    ring
  refine ⟨h_nonneg, ?_⟩
  rw [h_eq, div_le_iff₀ ha_pos]
  linarith

/-- Whenever `0 ≤ ω`, `0 ≤ T`, and `0 ≤ χ ≤ 1 / 4`, the geometric commutator tail
`starCutoffTail N ω T χ ℓ = 2 N ω T χ^(ℓ + 1) / (1 - χ)` is nonnegative and bounded above by the
explicit quarter-ratio majorant `starCutoffQuarterMajorant N ω T ℓ = (8 / 3) N ω T (1 / 4)^(ℓ + 1)`
(`interaction_star_patching.tex`, Eq. `eq:interaction-star-cutoff`, lines 36 and 69–75). -/
theorem starCutoffTail_nonneg_and_le_quarterMajorant
    (N : ℕ) {ω T χ : ℝ} (ℓ : ℕ)
    (hω : 0 ≤ ω) (hT : 0 ≤ T) (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1 / 4) :
    0 ≤ starCutoffTail N ω T χ ℓ ∧
      starCutoffTail N ω T χ ℓ ≤ starCutoffQuarterMajorant N ω T ℓ := by
  unfold starCutoffTail starCutoffQuarterMajorant
  have h_one_sub_pos : 0 < 1 - χ := by linarith
  have h_one_sub_ge : 3 / 4 ≤ 1 - χ := by linarith
  have h_nonneg : 0 ≤ 2 * (N : ℝ) * ω * T * χ ^ (ℓ + 1) / (1 - χ) := by
    positivity
  have h_pow_le : χ ^ (ℓ + 1) ≤ (1 / 4 : ℝ) ^ (ℓ + 1) :=
    pow_le_pow_left₀ hχ0 hχ (ℓ + 1)
  have h_num_nonneg : 0 ≤ 2 * (N : ℝ) * ω * T := by positivity
  have h_num_le :
      2 * (N : ℝ) * ω * T * χ ^ (ℓ + 1) ≤
        2 * (N : ℝ) * ω * T * (1 / 4 : ℝ) ^ (ℓ + 1) :=
    mul_le_mul_of_nonneg_left h_pow_le h_num_nonneg
  have h_maj_nonneg : 0 ≤ (8 / 3) * (N : ℝ) * ω * T * (1 / 4 : ℝ) ^ (ℓ + 1) := by
    positivity
  refine ⟨h_nonneg, ?_⟩
  rw [div_le_iff₀ h_one_sub_pos]
  calc
    2 * (N : ℝ) * ω * T * χ ^ (ℓ + 1)
      ≤ 2 * (N : ℝ) * ω * T * (1 / 4 : ℝ) ^ (ℓ + 1) := h_num_le
    _ = ((8 / 3) * (N : ℝ) * ω * T * (1 / 4 : ℝ) ^ (ℓ + 1)) * (3 / 4) := by ring
    _ ≤ ((8 / 3) * (N : ℝ) * ω * T * (1 / 4 : ℝ) ^ (ℓ + 1)) * (1 - χ) :=
      mul_le_mul_of_nonneg_left h_one_sub_ge h_maj_nonneg

/-! ## Section 2: Static Local Increment MPF Budget & Combined Uniform Node Error -/

/-- For nonnegative coupling `ω ≥ 0` and grid radius `R_grid ≥ 0`, the local cutoff-ball
Hamiltonian split norm `M_* = B (ω + Δ R_grid)` is nonnegative
(`interaction_star_patching.tex`, Eq. `eq:interaction-local-mpf`, line 104). -/
theorem localBallSplitNorm_nonneg
    (B Δ : ℕ) {ω R_grid : ℝ} (hω : 0 ≤ ω) (hR : 0 ≤ R_grid) :
    0 ≤ localBallSplitNorm B Δ ω R_grid := by
  unfold localBallSplitNorm
  positivity

/-- Uniform node error budget across the `2 a N` static local exponentials and the geometric
star-cutoff tail (`interaction_star_patching.tex`, lines 114–119):
1. For `1 ≤ a` and `1 ≤ N`, `2 a N` times the per-exponential budget `3 δ / (64 a N)` equals
   `(3 / 32) δ`.
2. When `twoAN_local_err ≤ (3 / 32) δ`, `tail_err ≤ δ / 12`, and `0 < δ`, the combined uniform
   node error satisfies `combinedNodeError twoAN_local_err tail_err ≤ (17 / 96) δ < δ`. -/
theorem static_exponentials_and_combined_node_error_bound
    {a N : ℕ} {δ twoAN_local_err tail_err : ℝ}
    (ha : 1 ≤ a) (hN : 1 ≤ N) (hδ : 0 < δ)
    (h_local : twoAN_local_err ≤ (3 / 32) * δ)
    (h_tail : tail_err ≤ δ / 12) :
    2 * (a : ℝ) * (N : ℝ) * singleStaticExpErrorBudget δ a N = (3 / 32) * δ ∧
      combinedNodeError twoAN_local_err tail_err ≤ (17 / 96) * δ ∧
      (17 / 96) * δ < δ ∧
      combinedNodeError twoAN_local_err tail_err < δ := by
  unfold singleStaticExpErrorBudget combinedNodeError
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h_denom_ne : 64 * (a : ℝ) * (N : ℝ) ≠ 0 := by positivity
  have h_sum_eq :
      2 * (a : ℝ) * (N : ℝ) * (3 * δ / (64 * (a : ℝ) * (N : ℝ))) = (3 / 32) * δ := by
    rw [← mul_div_assoc, div_eq_iff h_denom_ne]
    ring
  refine ⟨h_sum_eq, by linarith, by linarith, by linarith⟩

/-- For positive node arithmetic width `d_node > 0`, the core native gate count expression
`nativeGateCoreCount a N r B K_m d_node E` is strictly positive
(`interaction_star_patching.tex`, Eq. `eq:interaction-native-cost`, line 126). -/
theorem nativeGateCoreCount_pos
    (a N r B K_m : ℕ) {d_node : ℕ} (E : ℕ) (hd : 0 < d_node) :
    0 < nativeGateCoreCount a N r B K_m d_node E := by
  unfold nativeGateCoreCount
  have h_term2 : 0 < (E + 1) * d_node := Nat.mul_pos (Nat.succ_pos E) hd
  omega

/-! ## Section 3: Finite State-Preparation Error Budget & Weak-Coupling Dyadic Choice -/

/-- Four-part scaled block error budget in Theorem `thm:interaction-finite-state`
(`interaction_star_patching.tex`, lines 141 and 159–170):
for `0 < η`, `δ = finiteStateNodeDelta η = η / 128`, and synthesis multiplier `C = 32`:
1. A uniform node error `node_err < δ` weighted by `C = 32` contributes
   `weighted_node_err ≤ 32 * node_err < η / 4`.
2. Combining `weighted_node_err < η / 4` with `grid_err ≤ η`, `row_err ≤ η`, and
   `synth_err ≤ 32 * (η / 32) = η` yields total scaled block error
   `scaledBlockTotalError weighted_node_err grid_err row_err synth_err < (13 / 4) η < 4 η`. -/
theorem finite_state_four_part_block_error_budget
    {η node_err weighted_node_err grid_err row_err proj_word_err synth_err : ℝ}
    (hη : 0 < η)
    (h_node : node_err < finiteStateNodeDelta η)
    (h_weighted : weighted_node_err ≤ 32 * node_err)
    (h_grid : grid_err ≤ η)
    (h_row : row_err ≤ η)
    (h_proj : proj_word_err ≤ η / 32)
    (h_synth : synth_err ≤ 32 * proj_word_err) :
    weighted_node_err < η / 4 ∧
      synth_err ≤ η ∧
      scaledBlockTotalError weighted_node_err grid_err row_err synth_err < (13 / 4) * η ∧
      (13 / 4) * η < 4 * η ∧
      scaledBlockTotalError weighted_node_err grid_err row_err synth_err < 4 * η := by
  unfold finiteStateNodeDelta scaledBlockTotalError at *
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit dyadic weak-coupling bracket (`interaction_star_patching.tex`,
Corollary `cor:weak-coupling-bounded-degree`, lines 201–205):
when `e ≥ 1` is the least positive integer satisfying the integer power comparison
`N ^ u ≤ 2 ^ (v * e)` (so `2 ^ (v * (e - 1)) < N ^ u`), the dyadic coupling
`ω = dyadicCouplingValue e = 2⁻ᵉ` satisfies
`(dyadicCouplingValue e) ^ v ≤ 1 / ((N : ℝ) ^ u) < (2 * dyadicCouplingValue e) ^ v`,
confirming that `ω = 2⁻ᵉ` lies within a factor of `2` of `N⁻(u/v)`. -/
theorem weak_coupling_dyadic_bracket
    {N u v e : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e)
    (h_ge : N ^ u ≤ 2 ^ (v * e))
    (h_lt : 2 ^ (v * (e - 1)) < N ^ u) :
    (dyadicCouplingValue e) ^ v ≤ 1 / ((N : ℝ) ^ u) ∧
      1 / ((N : ℝ) ^ u) < (2 * dyadicCouplingValue e) ^ v := by
  have hNu_pos : (0 : ℝ) < (N : ℝ) ^ u := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  have h_ge_R : (N : ℝ) ^ u ≤ (2 : ℝ) ^ (v * e) := by exact_mod_cast h_ge
  have h_lt_R : (2 : ℝ) ^ (v * (e - 1)) < (N : ℝ) ^ u := by exact_mod_cast h_lt
  have h_omega_pos : 0 < (dyadicCouplingValue e) ^ v := by
    unfold dyadicCouplingValue
    positivity
  have h_two_omega_pos : 0 < (2 * dyadicCouplingValue e) ^ v := by
    unfold dyadicCouplingValue
    positivity
  have h_omega_cancel : (dyadicCouplingValue e) ^ v * (2 : ℝ) ^ (v * e) = 1 := by
    unfold dyadicCouplingValue
    rw [← pow_mul, mul_comm e v, ← mul_pow]
    norm_num
  have h_two_omega_eq : 2 * dyadicCouplingValue e = (2 : ℝ)⁻¹ ^ (e - 1) := by
    unfold dyadicCouplingValue
    conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
    ring
  have h_two_omega_cancel :
      (2 * dyadicCouplingValue e) ^ v * (2 : ℝ) ^ (v * (e - 1)) = 1 := by
    rw [h_two_omega_eq, ← pow_mul, mul_comm (e - 1) v, ← mul_pow]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hNu_pos]
    calc
      (dyadicCouplingValue e) ^ v * (N : ℝ) ^ u
        ≤ (dyadicCouplingValue e) ^ v * (2 : ℝ) ^ (v * e) :=
        mul_le_mul_of_nonneg_left h_ge_R (le_of_lt h_omega_pos)
      _ = 1 := h_omega_cancel
  · rw [div_lt_iff₀ hNu_pos]
    calc
      1 = (2 * dyadicCouplingValue e) ^ v * (2 : ℝ) ^ (v * (e - 1)) :=
        h_two_omega_cancel.symm
      _ < (2 * dyadicCouplingValue e) ^ v * (N : ℝ) ^ u :=
        mul_lt_mul_of_pos_left h_lt_R h_two_omega_pos

end QuantumAlgorithmResearch.LCHSCommutatorScaling.InteractionStarPatching

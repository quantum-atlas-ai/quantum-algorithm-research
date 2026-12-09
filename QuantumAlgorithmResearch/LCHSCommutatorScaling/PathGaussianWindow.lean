import QuantumAlgorithmResearch.LCHSCommutatorScaling.PathGaussianWindowModel
import Mathlib.Tactic
/-!
# Bounded-Component and Uniform Open-Path Output-Window Proofs

This module formalizes Proposition `prop:bounded-component-window` and Theorem
`thm:uniform-open-path-window` from
`output_window_scaling.tex`
(lines 121–321):

1. **Bounded-Component Schur Channel Sum and Window Criterion (`prop:bounded-component-window`)**:
   - `componentSchurCoeff_sandwich`: `m_C d_min ≤ Θ_C ≤ m_C d_max`.
   - `component_decay_dominance`: `(1 / 2) c₂ η ω² ≤ c₂ η ω² - C₃ |ω|³` under
     `C₃ |ω| ≤ (1 / 2) c₂ η`, and total bad-component decay exponent `badComponentsTotalExponent`.
   - `component_product_survival_lower_bound` and `polynomial_window_log_criterion`:
     product lower bound `η₀^R ≤ ∏ r, survival r` and logarithmic window equivalence
     `exp(-p_log_N) ≤ exp(-c m_bad ω²) ↔ c m_bad ω² ≤ p_log_N`.
2. **Open-Path Single-Particle Perturbation and Iterated Schwarz Bound
   (`thm:uniform-open-path-window`, lines 218–294)**:
   - `pathDiskRadius_pos_and_defect_bound`: `0 < pathDiskRadius c_T T ≤ 1 / 4` and
     `T * pathDiagonalDefectNorm zMax ≤ c_T / 6` for `zMax ≤ pathDiskRadius c_T T`.
   - `schwarz_uniform_product_bound`: `( |ω| / r_T )^N ≤ ( |ω| / r_T )^3` for all `N ≥ 3` and
     `|ω| ≤ r_T`, proving the `N`-independent cubic edge remainder `O_T(|ω|³)`.
3. **Open-Path Quadratic Coefficient `Θ_N = 2 d₂ + (N - 2) d₄` and Uniform-in-`N` Decay
   (`thm:uniform-open-path-window`, lines 301–314)**:
   - `openPathTheta_sandwich_and_special_values`: `N * min d₂ d₄ ≤ Θ_N ≤ N * max d₂ d₄` for
     `N ≥ 2`, plus exact evaluations at `N = 2, 3, 6` and connection to `pathThetaP3`, `pathThetaP6`.
   - `openPath_uniform_decay_exponent_bound`: proves
     `Θ_N ω² - C_T' N |ω|³ ≥ (1 / 2) min(d₂, d₄) N ω²` and `(1 / 2) * (...) ≥ c_T N ω²` with
     `c_T = (1 / 4) min(d₂, d₄)`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.PathGaussianWindow

open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling.OutputWindowScaling

/-! ## Section 1: Bounded-Component Schur Channel Sum & Window Criterion -/

/-- For any finite connected component `C : Finset V` whose vertex channel weights satisfy
`d_min ≤ channelWeight v ≤ d_max`, the component Schur coefficient
`Θ_C = componentSchurCoeff C channelWeight` satisfies
`|C| * d_min ≤ Θ_C ≤ |C| * d_max` (`output_window_scaling.tex`, lines 134 and 164–165). -/
theorem componentSchurCoeff_sandwich {V : Type*} (C : Finset V) (channelWeight : V → ℝ)
    {d_min d_max : ℝ}
    (hmin : ∀ v ∈ C, d_min ≤ channelWeight v)
    (hmax : ∀ v ∈ C, channelWeight v ≤ d_max) :
    (C.card : ℝ) * d_min ≤ componentSchurCoeff C channelWeight ∧
    componentSchurCoeff C channelWeight ≤ (C.card : ℝ) * d_max := by
  unfold componentSchurCoeff
  refine ⟨?_, ?_⟩
  · calc
      (C.card : ℝ) * d_min = ∑ _v ∈ C, d_min := by simp
      _ ≤ ∑ v ∈ C, channelWeight v := Finset.sum_le_sum hmin
  · calc
      ∑ v ∈ C, channelWeight v ≤ ∑ _v ∈ C, d_max := Finset.sum_le_sum hmax
      _ = (C.card : ℝ) * d_max := by simp

/-- Single-component and multi-component quadratic decay dominance
(`output_window_scaling.tex`, Proposition `prop:bounded-component-window`, lines 148–168):
when `0 ≤ c2`, `0 ≤ η`, and `C3 * |ω| ≤ (1 / 2) * c2 * η`, we have
`0 ≤ (1 / 2) * c2 * η * ω² ≤ componentDecayExponent c2 η C3 ω`, and across `m_bad` bad
component vertices, `badComponentsTotalExponent c2 η m_bad ω ≤ m_bad * componentDecayExponent c2 η C3 ω`. -/
theorem component_decay_dominance {c2 η C3 ω : ℝ} (m_bad : ℕ)
    (hc2 : 0 ≤ c2) (hη : 0 ≤ η) (hω : C3 * |ω| ≤ (1 / 2) * c2 * η) :
    0 ≤ (1 / 2) * c2 * η * ω ^ 2 ∧
    (1 / 2) * c2 * η * ω ^ 2 ≤ componentDecayExponent c2 η C3 ω ∧
    badComponentsTotalExponent c2 η m_bad ω ≤
      (m_bad : ℝ) * componentDecayExponent c2 η C3 ω := by
  unfold componentDecayExponent badComponentsTotalExponent
  have hω2 : 0 ≤ ω ^ 2 := sq_nonneg ω
  have hnonneg : 0 ≤ (1 / 2) * c2 * η * ω ^ 2 := by positivity
  have habs3 : |ω| ^ 3 = |ω| * ω ^ 2 := by
    calc
      |ω| ^ 3 = |ω| * |ω| ^ 2 := by ring
      _ = |ω| * ω ^ 2 := by rw [sq_abs]
  have hcub : C3 * |ω| ^ 3 ≤ (1 / 2) * c2 * η * ω ^ 2 := by
    calc
      C3 * |ω| ^ 3 = (C3 * |ω|) * ω ^ 2 := by rw [habs3, mul_assoc]
      _ ≤ ((1 / 2) * c2 * η) * ω ^ 2 := mul_le_mul_of_nonneg_right hω hω2
      _ = (1 / 2) * c2 * η * ω ^ 2 := by ring
  have hsingle : (1 / 2) * c2 * η * ω ^ 2 ≤ c2 * η * ω ^ 2 - C3 * |ω| ^ 3 := by linarith
  have hm : 0 ≤ (m_bad : ℝ) := Nat.cast_nonneg m_bad
  have htotal :
      (1 / 2) * c2 * η * (m_bad : ℝ) * ω ^ 2 ≤
        (m_bad : ℝ) * (c2 * η * ω ^ 2 - C3 * |ω| ^ 3) := by
    calc
      (1 / 2) * c2 * η * (m_bad : ℝ) * ω ^ 2
        = (m_bad : ℝ) * ((1 / 2) * c2 * η * ω ^ 2) := by ring
      _ ≤ (m_bad : ℝ) * (c2 * η * ω ^ 2 - C3 * |ω| ^ 3) :=
        mul_le_mul_of_nonneg_left hsingle hm
  exact ⟨hnonneg, hsingle, htotal⟩

/-- Product survival lower bound across `R` components and logarithmic polynomial-window
equivalence (`output_window_scaling.tex`, lines 170–179):
1. if `0 ≤ η₀` and `η₀ ≤ survival r` for all `r : Fin R`, then `η₀ ^ R ≤ ∏ r : Fin R, survival r`;
2. `exp(-p_log_N) ≤ exp(-c * m_bad * ω²) ↔ c * m_bad * ω² ≤ p_log_N`. -/
theorem component_product_survival_and_window_iff (R : ℕ) (survival : Fin R → ℝ)
    {η₀ c p_log_N ω : ℝ} (m_bad : ℕ)
    (hη0 : 0 ≤ η₀) (hsurv : ∀ r : Fin R, η₀ ≤ survival r) :
    η₀ ^ R ≤ (∏ r : Fin R, survival r) ∧
    (Real.exp (-p_log_N) ≤ Real.exp (-c * (m_bad : ℝ) * ω ^ 2) ↔
      c * (m_bad : ℝ) * ω ^ 2 ≤ p_log_N) := by
  refine ⟨?_, ?_⟩
  · calc
      η₀ ^ R = ∏ _r : Fin R, η₀ := by simp
      _ ≤ ∏ r : Fin R, survival r :=
        Finset.prod_le_prod₀ (fun _ _ => hη0) (fun r _ => hsurv r)
  · rw [Real.exp_le_exp]
    constructor <;> intro h <;> linarith

/-! ## Section 2: Open-Path Single-Particle Perturbation & Iterated Schwarz Product -/

/-- Polydisk radius positivity and single-particle perturbation bound
(`output_window_scaling.tex`, lines 218–241 and 267):
for `0 < c_T` and `0 < T`:
1. `0 < pathDiskRadius c_T T`,
2. `pathDiskRadius c_T T ≤ 1 / 4` and `pathDiskRadius c_T T ≤ c_T / (12 * T)`, and
3. whenever `zMax ≤ pathDiskRadius c_T T`, `T * pathDiagonalDefectNorm zMax ≤ c_T / 6`. -/
theorem pathDiskRadius_pos_and_defect_bound {c_T T zMax : ℝ}
    (hc : 0 < c_T) (hT : 0 < T) (hz : zMax ≤ pathDiskRadius c_T T) :
    0 < pathDiskRadius c_T T ∧
    pathDiskRadius c_T T ≤ 1 / 4 ∧
    pathDiskRadius c_T T ≤ c_T / (12 * T) ∧
    T * pathDiagonalDefectNorm zMax ≤ c_T / 6 := by
  unfold pathDiskRadius pathDiagonalDefectNorm at *
  have hpos : 0 < min (1 / 4) (c_T / (12 * T)) := lt_min (by norm_num) (by positivity)
  have hle1 : min (1 / 4) (c_T / (12 * T)) ≤ 1 / 4 := min_le_left _ _
  have hle2 : min (1 / 4) (c_T / (12 * T)) ≤ c_T / (12 * T) := min_le_right _ _
  have hz_le : zMax ≤ c_T / (12 * T) := hz.trans hle2
  have hT_ne : T ≠ 0 := hT.ne'
  have hdefect : T * (2 * zMax) ≤ c_T / 6 := by
    calc
      T * (2 * zMax) = (2 * T) * zMax := by ring
      _ ≤ (2 * T) * (c_T / (12 * T)) :=
        mul_le_mul_of_nonneg_left hz_le (by positivity)
      _ = c_T / 6 := by
        field_simp [hT_ne]
        ring
  exact ⟨hpos, hle1, hle2, hdefect⟩

/-- Iterated Schwarz product bound on the uniform diagonal (`output_window_scaling.tex`,
Eq. `eq:path-edge-schwarz`, lines 286–294):
for `3 ≤ N`, `0 < r_T`, and `|ω| ≤ r_T`, the `N`-fold Schwarz product satisfies
`schwarzProductFactor N (fun _ => ω) r_T = (|ω| / r_T) ^ N ≤ (|ω| / r_T) ^ 3`,
bounding the near-zero edge eigenvalue uniformly in `N` by `O_T(|ω|³)`. -/
theorem schwarz_uniform_product_bound (N : ℕ) {ω r_T : ℝ}
    (hN : 3 ≤ N) (hr : 0 < r_T) (hω : |ω| ≤ r_T) :
    schwarzProductFactor N (fun _ => ω) r_T = (|ω| / r_T) ^ N ∧
    0 ≤ (|ω| / r_T) ^ N ∧
    (|ω| / r_T) ^ N ≤ (|ω| / r_T) ^ 3 := by
  unfold schwarzProductFactor schwarzCoordFactor
  have hprod : (∏ _j : Fin N, (|ω| / r_T)) = (|ω| / r_T) ^ N := by simp [div_pow]
  have hnonneg : 0 ≤ |ω| / r_T := div_nonneg (abs_nonneg ω) hr.le
  have hle_one : |ω| / r_T ≤ 1 := (div_le_one hr).mpr hω
  have hpow_le : (|ω| / r_T) ^ N ≤ (|ω| / r_T) ^ 3 :=
    pow_le_pow_of_le_one hnonneg hle_one hN
  exact ⟨hprod, pow_nonneg hnonneg N, hpow_le⟩

/-! ## Section 3: Open-Path Quadratic Coefficient `Θ_N` & Uniform-in-`N` Decay -/

/-- Sandwich and special values of `openPathTheta N d2 d4 = 2 d₂ + (N - 2) d₄`
(`output_window_scaling.tex`, lines 302–313 and 481–486):
for all `2 ≤ N`:
1. `N * min d₂ d₄ ≤ openPathTheta N d2 d4 ≤ N * max d₂ d₄`,
2. `openPathTheta 2 d2 d4 = 2 * d2`,
3. `openPathTheta 3 d2 d4 = 2 * d2 + d4 = pathThetaP3 d2 d4`,
4. `openPathTheta 6 d2 d4 = 2 * d2 + 4 * d4 = pathThetaP6 d2 d4`, and
5. `2 * openPathTheta 3 d2 d4 - openPathTheta 6 d2 d4 = 2 * (d2 - d4)`. -/
theorem openPathTheta_sandwich_and_special_values (N : ℕ) (d2 d4 : ℝ)
    (hN : 2 ≤ N) :
    (N : ℝ) * min d2 d4 ≤ openPathTheta N d2 d4 ∧
    openPathTheta N d2 d4 ≤ (N : ℝ) * max d2 d4 ∧
    openPathTheta 2 d2 d4 = 2 * d2 ∧
    openPathTheta 3 d2 d4 = pathThetaP3 d2 d4 ∧
    openPathTheta 6 d2 d4 = pathThetaP6 d2 d4 ∧
    2 * openPathTheta 3 d2 d4 - openPathTheta 6 d2 d4 = 2 * (d2 - d4) := by
  unfold openPathTheta pathThetaP3 pathThetaP6
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_sub : 0 ≤ (N : ℝ) - 2 := by linarith
  have hmin1 : min d2 d4 ≤ d2 := min_le_left d2 d4
  have hmin2 : min d2 d4 ≤ d4 := min_le_right d2 d4
  have hmax1 : d2 ≤ max d2 d4 := le_max_left d2 d4
  have hmax2 : d4 ≤ max d2 d4 := le_max_right d2 d4
  have hlow : (N : ℝ) * min d2 d4 ≤ 2 * d2 + ((N : ℝ) - 2) * d4 := by
    calc
      (N : ℝ) * min d2 d4 = 2 * min d2 d4 + ((N : ℝ) - 2) * min d2 d4 := by ring
      _ ≤ 2 * d2 + ((N : ℝ) - 2) * d4 := by
        nlinarith [mul_le_mul_of_nonneg_left hmin2 hN_sub]
  have hhigh : 2 * d2 + ((N : ℝ) - 2) * d4 ≤ (N : ℝ) * max d2 d4 := by
    calc
      2 * d2 + ((N : ℝ) - 2) * d4 ≤ 2 * max d2 d4 + ((N : ℝ) - 2) * max d2 d4 := by
        nlinarith [mul_le_mul_of_nonneg_left hmax2 hN_sub]
      _ = (N : ℝ) * max d2 d4 := by ring
  refine ⟨hlow, hhigh, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num
  ring

/-- Uniform-in-`N` open-path decay exponent bound (Theorem `thm:uniform-open-path-window`,
lines 191–195 and 309–314):
for `2 ≤ N` and `C_T_prime * |ω| ≤ (1 / 2) * min d2 d4`, we have
`((1 / 2) * min d2 d4) * N * ω² ≤ openPathDecayExponent N d2 d4 C_T_prime ω`, and with
`c_T = (1 / 4) * min d2 d4`,
`c_T * N * ω² ≤ (1 / 2) * openPathDecayExponent N d2 d4 C_T_prime ω`. -/
theorem openPath_uniform_decay_exponent_bound (N : ℕ) {d2 d4 C_T_prime ω : ℝ}
    (hN : 2 ≤ N)
    (hω : C_T_prime * |ω| ≤ (1 / 2) * min d2 d4) :
    ((1 / 2) * min d2 d4) * (N : ℝ) * ω ^ 2 ≤
      openPathDecayExponent N d2 d4 C_T_prime ω ∧
    ((1 / 4) * min d2 d4) * (N : ℝ) * ω ^ 2 ≤
      (1 / 2) * openPathDecayExponent N d2 d4 C_T_prime ω := by
  unfold openPathDecayExponent
  have htheta_low := (openPathTheta_sandwich_and_special_values N d2 d4 hN).1
  have hNω2 : 0 ≤ (N : ℝ) * ω ^ 2 := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg ω)
  have hω2 : 0 ≤ ω ^ 2 := sq_nonneg ω
  have htheta_ω2 :
      (N : ℝ) * min d2 d4 * ω ^ 2 ≤ openPathTheta N d2 d4 * ω ^ 2 :=
    mul_le_mul_of_nonneg_right htheta_low hω2
  have habs3 : |ω| ^ 3 = |ω| * ω ^ 2 := by
    calc
      |ω| ^ 3 = |ω| * |ω| ^ 2 := by ring
      _ = |ω| * ω ^ 2 := by rw [sq_abs]
  have hrem_le :
      C_T_prime * (N : ℝ) * |ω| ^ 3 ≤ ((1 / 2) * min d2 d4) * (N : ℝ) * ω ^ 2 := by
    calc
      C_T_prime * (N : ℝ) * |ω| ^ 3 = (C_T_prime * |ω|) * ((N : ℝ) * ω ^ 2) := by
        rw [habs3]
        ring
      _ ≤ ((1 / 2) * min d2 d4) * ((N : ℝ) * ω ^ 2) :=
        mul_le_mul_of_nonneg_right hω hNω2
      _ = ((1 / 2) * min d2 d4) * (N : ℝ) * ω ^ 2 := by ring
  have hmain :
      ((1 / 2) * min d2 d4) * (N : ℝ) * ω ^ 2 ≤
        openPathTheta N d2 d4 * ω ^ 2 - C_T_prime * (N : ℝ) * |ω| ^ 3 := by
    linarith
  exact ⟨hmain, by linarith⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.PathGaussianWindow

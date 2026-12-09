import QuantumAlgorithmResearch.LCHSCommutatorScaling.TwoTermOptimalBlockModel
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
set_option backward.isDefEq.respectTransparency false
/-!
# Two-Term Optimal Success Block, Perturbation Stability, and Conditional Coherent-Read Proofs

This module formalizes the mathematical results of Sections 3, 4, and 5 of
`mathematical-notes.tex`:
1. **Two-Term Optimal Block Decomposition & Normalization (`notes:two-term`, lines 199–222)**:
   - `twoTermUnitRadius_pos`, `twoTerm_unitary_branch_norm_one`,
     `twoTerm_prep_weights_sum_one`, `twoTerm_vs_threeTerm_mass_comparison`.
2. **Two-Term Success Probability Sandwich, Perturbation Stability, and Coarse-Step Obstruction
   (`notes:filtering` lines 174–186, `notes:two-term` lines 213, 239–247)**:
   - `twoTerm_success_probability_mem_Icc`, `twoTerm_perturbed_block_stability`,
     `coarse_trotter_discretization_dark_state_obstruction`.
3. **Conditional Coherent-Read 4-Branch Identity & Common-`α` Success Lower Bound
   (`notes:read`, lines 266–277)**:
   - `oscillatoryKappaStar_gt_one_and_sq`, `conditionalReadWeights_nonneg_and_sum`,
     `conditionalRead_common_alpha_success_lower`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Two-Term Optimal Block Decomposition & Normalization (`notes:two-term`) -/

/-- The unitary-branch radius `r = twoTermUnitRadius d = √(1 + d²)` satisfies `1 ≤ r` and `0 < r`
(`mathematical-notes.tex`, line 200). -/
theorem twoTermUnitRadius_pos (d : ℝ) :
    1 ≤ twoTermUnitRadius d ∧ 0 < twoTermUnitRadius d := by
  unfold twoTermUnitRadius
  have h1 := one_le_sqrt_one_add_sq d
  exact ⟨h1, lt_of_lt_of_le one_pos h1⟩

/-- On the unit hyperboloid `c² + h² - d² = 1`, we have `c² + h² = (twoTermUnitRadius d)²` and
`(c / twoTermUnitRadius d)² + (h / twoTermUnitRadius d)² = 1`, so `U = (c I + i h P) / r` has
unit Euclidean coefficient norm (`mathematical-notes.tex`, lines 200–203 and 224–225). -/
theorem twoTerm_unitary_branch_norm_one {c h d : ℝ}
    (hhyp : c ^ 2 + h ^ 2 - d ^ 2 = 1) :
    c ^ 2 + h ^ 2 = (twoTermUnitRadius d) ^ 2 ∧
    (c / twoTermUnitRadius d) ^ 2 + (h / twoTermUnitRadius d) ^ 2 = 1 := by
  unfold twoTermUnitRadius
  have hsq : (Real.sqrt (1 + d ^ 2)) ^ 2 = 1 + d ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hc_add_h : c ^ 2 + h ^ 2 = (Real.sqrt (1 + d ^ 2)) ^ 2 := by linarith
  have hr_pos : 0 < Real.sqrt (1 + d ^ 2) := (twoTermUnitRadius_pos d).2
  have hr_ne : Real.sqrt (1 + d ^ 2) ≠ 0 := hr_pos.ne'
  refine ⟨hc_add_h, ?_⟩
  rw [div_pow, div_pow, ← add_div, hc_add_h, div_self (pow_ne_zero 2 hr_ne)]

/-- The two-term preparation weights `√(r / R)` and `√(|d| / R)` have squared amplitudes
summing to `1` (`mathematical-notes.tex`, lines 209–211). -/
theorem twoTerm_prep_weights_sum_one (d : ℝ) :
    twoTermUnitRadius d / twoTermBlockRadius d + |d| / twoTermBlockRadius d = 1 ∧
    (twoTermPrepWeightU d) ^ 2 + (twoTermPrepWeightQ d) ^ 2 = 1 := by
  have hR_pos : 0 < twoTermBlockRadius d := sharpGramRadius_pos d
  have hR_ne : twoTermBlockRadius d ≠ 0 := hR_pos.ne'
  have hsum : twoTermUnitRadius d + |d| = twoTermBlockRadius d := rfl
  have h1 : twoTermUnitRadius d / twoTermBlockRadius d + |d| / twoTermBlockRadius d = 1 := by
    rw [← add_div, hsum, div_self hR_ne]
  have hr_nonneg : 0 ≤ twoTermUnitRadius d / twoTermBlockRadius d :=
    div_nonneg (twoTermUnitRadius_pos d).2.le hR_pos.le
  have hd_nonneg : 0 ≤ |d| / twoTermBlockRadius d :=
    div_nonneg (abs_nonneg d) hR_pos.le
  unfold twoTermPrepWeightU twoTermPrepWeightQ
  rw [Real.sq_sqrt hr_nonneg, Real.sq_sqrt hd_nonneg]
  exact ⟨h1, h1⟩

/-- Comparison between the optimal two-term block radius `R = r + |d|` and the three-term
`ℓ₁` coefficient mass `|c| + |h| + |d|` on the unit hyperboloid `c² + h² - d² = 1`:
`R ≤ |c| + |h| + |d| ≤ √2 r + |d| ≤ (3 / 2) R`
(`mathematical-notes.tex`, lines 218–222). -/
theorem twoTerm_vs_threeTerm_mass_comparison {c h d : ℝ}
    (hhyp : c ^ 2 + h ^ 2 - d ^ 2 = 1) :
    twoTermBlockRadius d ≤ |c| + |h| + |d| ∧
    |c| + |h| + |d| ≤ Real.sqrt 2 * twoTermUnitRadius d + |d| ∧
    |c| + |h| + |d| ≤ (3 / 2) * twoTermBlockRadius d := by
  have hr_le_abs : twoTermUnitRadius d ≤ |c| + |h| := by
    unfold twoTermUnitRadius
    have hnonneg : 0 ≤ |c| + |h| := by positivity
    rw [← Real.sqrt_sq hnonneg]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_abs c, sq_abs h, mul_nonneg (abs_nonneg c) (abs_nonneg h)]
  have hlow : twoTermBlockRadius d ≤ |c| + |h| + |d| := by
    unfold twoTermBlockRadius Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius
    unfold twoTermUnitRadius at hr_le_abs
    linarith
  have hcs := abs_add_abs_le_sqrt_two_mul_sqrt c h d hhyp
  have hmid : |c| + |h| + |d| ≤ Real.sqrt 2 * twoTermUnitRadius d + |d| := by
    unfold twoTermUnitRadius
    linarith
  have hhigh := idealCoefficientMass_le_three_halves_sharpGramRadius c h d hhyp
  unfold idealCoefficientMass at hhigh
  exact ⟨hlow, hmid, hhigh⟩

/-! ## Section 2: Success Probability Sandwich, Perturbation Stability & Coarse-Step Obstruction -/

/-- Exact two-term success probability sandwich (`mathematical-notes.tex`, line 213):
if `R⁻¹ ≤ ‖M x‖ ≤ R`, then `p(x) = (‖M x‖ / R)² ∈ [R⁻⁴, 1]`, and if `R ≤ κ`, then
`κ⁻⁴ ≤ (‖M x‖ / R)²` (`mathematical-notes.tex`, lines 217–218). -/
theorem twoTerm_success_probability_mem_Icc {d normMx κ : ℝ}
    (hlow : (twoTermBlockRadius d)⁻¹ ≤ normMx)
    (hhigh : normMx ≤ twoTermBlockRadius d)
    (hκ : twoTermBlockRadius d ≤ κ) :
    (twoTermBlockRadius d)⁻¹ ^ 4 ≤ (normMx / twoTermBlockRadius d) ^ 2 ∧
    (normMx / twoTermBlockRadius d) ^ 2 ≤ 1 ∧
    κ⁻¹ ^ 4 ≤ (normMx / twoTermBlockRadius d) ^ 2 := by
  set R := twoTermBlockRadius d
  have hR_pos : 0 < R := sharpGramRadius_pos d
  have hR_inv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  have hnorm_nonneg : 0 ≤ normMx := le_trans hR_inv_pos.le hlow
  have hdiv_low : R⁻¹ ^ 2 ≤ normMx / R := by
    calc
      R⁻¹ ^ 2 = R⁻¹ / R := by rw [sq, div_eq_mul_inv]
      _ ≤ normMx / R := div_le_div_of_nonneg_right hlow hR_pos.le
  have hpow4_low : R⁻¹ ^ 4 ≤ (normMx / R) ^ 2 := by
    calc
      R⁻¹ ^ 4 = (R⁻¹ ^ 2) ^ 2 := by ring
      _ ≤ (normMx / R) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv_low 2
  have hdiv_high : normMx / R ≤ 1 := (div_le_one hR_pos).mpr hhigh
  have hpow2_high : (normMx / R) ^ 2 ≤ 1 := by
    calc
      (normMx / R) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hnorm_nonneg hR_pos.le) hdiv_high 2
      _ = 1 := one_pow 2
  have hκ_inv_le : κ⁻¹ ≤ R⁻¹ := inv_anti₀ hR_pos hκ
  have hκ_pos : 0 < κ := lt_of_lt_of_le hR_pos hκ
  have hκ4_le_R4 : κ⁻¹ ^ 4 ≤ R⁻¹ ^ 4 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hκ_pos.le) hκ_inv_le 4
  exact ⟨hpow4_low, hpow2_high, hκ4_le_R4.trans hpow4_low⟩

/-- Perturbation stability of the successful block near `d = 0` (`mathematical-notes.tex`,
lines 239–247, and error transport Eq. on line 185):
for `0 < κ`, `0 ≤ η ≤ 1 / (2 * κ²)`, `κ⁻² - η ≤ ‖B̃ x‖`, and `κ⁻² ≤ ‖(M / R) x‖`:
1. `1 / (2 * κ²) ≤ ‖B̃ x‖`,
2. `1 / (4 * κ⁴) ≤ ‖B̃ x‖²` (perturbed success probability lower bound), and
3. `2 * η / ‖(M / R) x‖ ≤ 2 * η * κ²` (normalized output vector error bound). -/
theorem twoTerm_perturbed_block_stability {κ η normBtildeX normMx_over_R : ℝ}
    (hκ : 0 < κ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (2 * κ ^ 2))
    (hB : κ⁻¹ ^ 2 - η ≤ normBtildeX)
    (hM : κ⁻¹ ^ 2 ≤ normMx_over_R) :
    1 / (2 * κ ^ 2) ≤ normBtildeX ∧
    1 / (4 * κ ^ 4) ≤ normBtildeX ^ 2 ∧
    2 * η / normMx_over_R ≤ 2 * η * κ ^ 2 := by
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hκ_inv_sq : κ⁻¹ ^ 2 = 1 / κ ^ 2 := by rw [inv_pow, one_div]
  have hhalf_sub : 1 / (2 * κ ^ 2) = κ⁻¹ ^ 2 - 1 / (2 * κ ^ 2) := by
    rw [hκ_inv_sq]
    field_simp [hκ_ne]
    ring
  have hB_low : 1 / (2 * κ ^ 2) ≤ normBtildeX := by
    linarith
  have hB_sq_low : 1 / (4 * κ ^ 4) ≤ normBtildeX ^ 2 := by
    calc
      1 / (4 * κ ^ 4) = (1 / (2 * κ ^ 2)) ^ 2 := by ring
      _ ≤ normBtildeX ^ 2 := pow_le_pow_left₀ (by positivity) hB_low 2
  have hκ_inv_sq_pos : 0 < κ⁻¹ ^ 2 := by positivity
  have hdiv_le : 2 * η / normMx_over_R ≤ 2 * η * κ ^ 2 := by
    calc
      2 * η / normMx_over_R ≤ 2 * η / (κ⁻¹ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hκ_inv_sq_pos hM
      _ = 2 * η * κ ^ 2 := by
        rw [inv_pow, div_inv_eq_mul]
  exact ⟨hB_low, hB_sq_low, hdiv_le⟩

/-- Discretization-induced dark-state obstruction for coarse Trotter steps
(`mathematical-notes.tex`, lines 174–180):
whereas continuous exponential decay satisfies `exp(-2 c T) < 1` for every `c, T > 0`,
at the resonant step `Δ = π / ω` we have `cos π = -1`, `sin π = 0`, and the discrete
`m`-step survival factor on the dark basis vector is `((-1)^m)² = 1`. -/
theorem coarse_trotter_discretization_dark_state_obstruction {c T : ℝ}
    (hc : 0 < c) (hT : 0 < T) (m : ℕ) :
    Real.exp (-2 * c * T) < 1 ∧
    Real.cos Real.pi = -1 ∧
    Real.sin Real.pi = 0 ∧
    ((-1 : ℝ) ^ m) ^ 2 = 1 := by
  have hexp : Real.exp (-2 * c * T) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    nlinarith
  have hpow : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  exact ⟨hexp, Real.cos_pi, Real.sin_pi, hpow⟩

/-! ## Section 3: Conditional Coherent-Read 4-Branch Identity & Common-`α` Success Lower Bound -/

/-- For `w_min > a > 0`, the sector condition bound `oscillatoryKappaStar a w_min` satisfies
`1 < κ_*` and `κ_*² = (w_min + a) / (w_min - a)` (`mathematical-notes.tex`, line 266). -/
theorem oscillatoryKappaStar_gt_one_and_sq {a w_min : ℝ}
    (ha : 0 < a) (hw : a < w_min) :
    1 < oscillatoryKappaStar a w_min ∧
    (oscillatoryKappaStar a w_min) ^ 2 = (w_min + a) / (w_min - a) := by
  unfold oscillatoryKappaStar
  have hsub : 0 < w_min - a := sub_pos.mpr hw
  have h1_lt : 1 < (w_min + a) / (w_min - a) := by
    rw [one_lt_div hsub]
    linarith
  have hnonneg : 0 ≤ (w_min + a) / (w_min - a) := le_trans zero_le_one h1_lt.le
  refine ⟨?_, Real.sq_sqrt hnonneg⟩
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one h1_lt

/-- Four-branch conditional coherent-read identity (`mathematical-notes.tex`, lines 268–274):
for `0 ≤ r` and `r + |d| ≤ α`:
1. all four branch weights `conditionalReadWeights r d α i` are nonnegative,
2. their `ℓ₁` sum is the common sector-independent normalization `α`,
3. the last two padding branches `(+I, -I)` cancel identically, and
4. for any branch values `branchVal` with `branchVal 2 = branchVal 3`, the signed four-branch
   sum equals `r * branchVal 0 + |d| * branchVal 1`. -/
theorem conditionalReadWeights_nonneg_and_sum {r d α : ℝ} (branchVal : Fin 4 → ℝ)
    (hr : 0 ≤ r) (hα : r + |d| ≤ α) (hb23 : branchVal 2 = branchVal 3) :
    (∀ i : Fin 4, 0 ≤ conditionalReadWeights r d α i) ∧
    (∑ i : Fin 4, conditionalReadWeights r d α i = α) ∧
    conditionalReadSigns 2 * conditionalReadWeights r d α 2 +
      conditionalReadSigns 3 * conditionalReadWeights r d α 3 = 0 ∧
    (∑ i : Fin 4,
      conditionalReadSigns i * (conditionalReadWeights r d α i * branchVal i)) =
        r * branchVal 0 + |d| * branchVal 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [conditionalReadWeights] <;> linarith
  · simp [Fin.sum_univ_four, conditionalReadWeights]
    ring
  · simp [conditionalReadSigns, conditionalReadWeights]
  · simp [Fin.sum_univ_four, conditionalReadSigns, conditionalReadWeights, hb23]

/-- Common-`α` success probability lower bound for the conditional coherent-read block
(`mathematical-notes.tex`, lines 274–276):
if `0 < κ_*`, `1 ≤ R_j ≤ κ_*`, `κ_* ≤ α ≤ 2 * κ_*`, and `R_j⁻¹ ≤ ‖M_j x‖`, then
`1 / (4 * κ_*⁴) ≤ (‖M_j x‖ / α)²`. -/
theorem conditionalRead_common_alpha_success_lower {κ_star R_j α normMjX : ℝ}
    (hκ : 0 < κ_star) (hR1 : 1 ≤ R_j) (hRκ : R_j ≤ κ_star)
    (_hκα : κ_star ≤ α) (hα2 : α ≤ 2 * κ_star)
    (hM : R_j⁻¹ ≤ normMjX) :
    1 / (4 * κ_star ^ 4) ≤ (normMjX / α) ^ 2 := by
  have hR_pos : 0 < R_j := lt_of_lt_of_le one_pos hR1
  have hα_pos : 0 < α := lt_of_lt_of_le hκ _hκα
  have hκ_inv_le_M : κ_star⁻¹ ≤ normMjX :=
    (inv_anti₀ hR_pos hRκ).trans hM
  have hdiv_low : 1 / (2 * κ_star ^ 2) ≤ normMjX / α := by
    calc
      1 / (2 * κ_star ^ 2) = κ_star⁻¹ / (2 * κ_star) := by
        have hκ_ne : κ_star ≠ 0 := hκ.ne'
        field_simp [hκ_ne]
      _ ≤ normMjX / (2 * κ_star) :=
        div_le_div_of_nonneg_right hκ_inv_le_M (by positivity)
      _ ≤ normMjX / α :=
        div_le_div_of_nonneg_left (le_trans (inv_nonneg.mpr hκ.le) hκ_inv_le_M) hα_pos hα2
  calc
    1 / (4 * κ_star ^ 4) = (1 / (2 * κ_star ^ 2)) ^ 2 := by ring
    _ ≤ (normMjX / α) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv_low 2

end QuantumAlgorithmResearch.LCHSCommutatorScaling

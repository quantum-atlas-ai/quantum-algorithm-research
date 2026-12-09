import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CommonGaussianBitCoupling
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalGaussianDensity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Qatlib.Concepts.FairRandomBits.RationalReject.FiniteLaws
set_option backward.isDefEq.respectTransparency false
/-!
# Actual half-open Gaussian bins

The total bin map uses the same uniform grid as the rational midpoint table.
Its tail label includes the right truncation endpoint. Exact fibers give both
measurability and the deterministic midpoint error. The closed Chebyshev event
handles this endpoint without changing the partition on a null set.

The final bound compares the actual decoder's finite label law with the
Gaussian law conditioned on the truncation interval. It does not compare a
continuous law and a discrete midpoint law in total variation.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory


namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.UniformGaussianBins

noncomputable section

/-- Width of the actual uniform grid, total also when `N = 0`. -/
def uniformWidth (T : ℚ) (N : ℕ) : ℝ := 2 * (T : ℝ) / (N : ℝ)

/-- Real endpoints of the rational grid. -/
def uniformEndpoint (T : ℚ) (N k : ℕ) : ℝ :=
  -(T : ℝ) + (k : ℝ) * uniformWidth T N

/-- Every cell is left closed and right open, including the last cell. -/
def uniformCell (T : ℚ) (N : ℕ) (j : Fin N) : Set ℝ :=
  Set.Ico (uniformEndpoint T N j.val) (uniformEndpoint T N (j.val + 1))

/-- A checked index does not wrap an out-of-range value back into the grid. -/
def checkedBinIndex (N k : ℕ) : Option (Fin N) :=
  if hk : k < N then some ⟨k, hk⟩ else none

/-- Total actual bin map. The outer guard prevents natural floor from clipping
the negative tail into cell zero. -/
def uniformBin (T : ℚ) (N : ℕ) (x : ℝ) : Option (Fin N) :=
  if x ∈ Set.Ico (-(T : ℝ)) (T : ℝ) then
    checkedBinIndex N ⌊(x + (T : ℝ)) / uniformWidth T N⌋₊
  else none

theorem uniformWidth_pos {T : ℚ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    0 < uniformWidth T N := by
  unfold uniformWidth
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

@[simp] theorem uniformEndpoint_zero (T : ℚ) (N : ℕ) :
    uniformEndpoint T N 0 = -(T : ℝ) := by simp [uniformEndpoint]

theorem uniformWidth_mul_card (T : ℚ) {N : ℕ} (hN : 0 < N) :
    uniformWidth T N * (N : ℝ) = 2 * (T : ℝ) := by
  unfold uniformWidth
  exact div_mul_cancel₀ _ (by exact_mod_cast Nat.ne_of_gt hN)

theorem uniformEndpoint_top (T : ℚ) {N : ℕ} (hN : 0 < N) :
    uniformEndpoint T N N = (T : ℝ) := by
  unfold uniformEndpoint
  have h := uniformWidth_mul_card T hN
  nlinarith

theorem uniformEndpoint_succ (T : ℚ) (N k : ℕ) :
    uniformEndpoint T N (k + 1) = uniformEndpoint T N k + uniformWidth T N := by
  simp only [uniformEndpoint, Nat.cast_add, Nat.cast_one]
  ring

theorem uniformEndpoint_mono {T : ℚ} (hT : 0 ≤ T) (N : ℕ) :
    Monotone (uniformEndpoint T N) := by
  intro i j hij
  have hw : 0 ≤ uniformWidth T N := by
    unfold uniformWidth
    have ht : (0 : ℝ) ≤ T := by exact_mod_cast hT
    positivity
  unfold uniformEndpoint
  have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hij' hw)

theorem uniformCell_subset {T : ℚ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (j : Fin N) : uniformCell T N j ⊆ Set.Ico (-(T : ℝ)) (T : ℝ) := by
  intro x hx
  have hl := uniformEndpoint_mono hT.le N (Nat.zero_le j.val)
  have hu := uniformEndpoint_mono hT.le N (Nat.succ_le_of_lt j.isLt)
  rw [uniformEndpoint_zero] at hl
  rw [uniformEndpoint_top T hN] at hu
  exact ⟨hl.trans hx.1, hx.2.trans_le hu⟩

theorem measurableSet_uniformCell (T : ℚ) (N : ℕ) (j : Fin N) :
    MeasurableSet (uniformCell T N j) := measurableSet_Ico

private theorem checkedBinIndex_some_iff (N k : ℕ) (j : Fin N) :
    checkedBinIndex N k = some j ↔ k = j.val := by
  unfold checkedBinIndex
  by_cases hk : k < N
  · simp [hk, Fin.ext_iff]
  · simp only [dif_neg hk, reduceCtorEq, false_iff]
    intro h
    exact hk (h ▸ j.isLt)

private theorem coordinate_bounds {T : ℚ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Set.Ico (-(T : ℝ)) (T : ℝ)) :
    0 ≤ (x + (T : ℝ)) / uniformWidth T N ∧
      (x + (T : ℝ)) / uniformWidth T N < (N : ℝ) := by
  have hw := uniformWidth_pos hT hN
  constructor
  · exact div_nonneg (by linarith [hx.1]) hw.le
  · apply (div_lt_iff₀ hw).mpr
    have he := uniformWidth_mul_card T hN
    nlinarith [hx.2]

/-- Exact pointwise fibers; no almost-everywhere endpoint convention is used. -/
theorem uniformBin_some_iff {T : ℚ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (x : ℝ) (j : Fin N) :
    uniformBin T N x = some j ↔ x ∈ uniformCell T N j := by
  have hw := uniformWidth_pos hT hN
  constructor
  · intro hx
    have hi : x ∈ Set.Ico (-(T : ℝ)) (T : ℝ) := by
      by_contra hi
      simp [uniformBin, hi] at hx
    have hf : ⌊(x + (T : ℝ)) / uniformWidth T N⌋₊ = j.val := by
      exact (checkedBinIndex_some_iff _ _ j).mp (by simpa [uniformBin, hi] using hx)
    have hb := (Nat.floor_eq_iff (coordinate_bounds hT hN hi).1).mp hf
    have hl := (le_div_iff₀ hw).mp hb.1
    have hu := (div_lt_iff₀ hw).mp hb.2
    change uniformEndpoint T N j.val ≤ x ∧ x < uniformEndpoint T N (j.val + 1)
    simp only [uniformEndpoint, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  · intro hx
    have hi := uniformCell_subset hT hN j hx
    have hf : ⌊(x + (T : ℝ)) / uniformWidth T N⌋₊ = j.val := by
      apply (Nat.floor_eq_iff (coordinate_bounds hT hN hi).1).mpr
      change uniformEndpoint T N j.val ≤ x ∧
        x < uniformEndpoint T N (j.val + 1) at hx
      simp only [uniformEndpoint, Nat.cast_add, Nat.cast_one] at hx
      constructor
      · apply (le_div_iff₀ hw).mpr
        linarith [hx.1]
      · apply (div_lt_iff₀ hw).mpr
        linarith [hx.2]
    simpa only [uniformBin, if_pos hi] using (checkedBinIndex_some_iff _ _ j).mpr hf

theorem uniformBin_none_iff {T : ℚ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (x : ℝ) :
    uniformBin T N x = none ↔ x ∉ Set.Ico (-(T : ℝ)) (T : ℝ) := by
  by_cases hi : x ∈ Set.Ico (-(T : ℝ)) (T : ℝ)
  · have hb := coordinate_bounds hT hN hi
    have hf := (Nat.floor_lt hb.1).mpr hb.2
    simp [uniformBin, hi, checkedBinIndex, hf]
  · simp [uniformBin, hi]

theorem uniformBin_preimage_some {T : ℚ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (j : Fin N) : uniformBin T N ⁻¹' {some j} = uniformCell T N j := by
  ext x
  exact uniformBin_some_iff hT hN x j

theorem uniformBin_preimage_none {T : ℚ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    uniformBin T N ⁻¹' {none} = (Set.Ico (-(T : ℝ)) (T : ℝ))ᶜ := by
  ext x
  exact uniformBin_none_iff hT hN x

/-- The total map is measurable even for degenerate parameters. -/
theorem measurable_uniformBin (T : ℚ) (N : ℕ) : Measurable (uniformBin T N) := by
  have hf : Measurable (fun x : ℝ => ⌊(x + (T : ℝ)) / uniformWidth T N⌋₊) :=
    ((measurable_id.add_const _).div_const _).nat_floor
  exact Measurable.ite measurableSet_Ico
    ((measurable_of_countable (checkedBinIndex N)).comp hf) measurable_const

/-- Identify the geometric midpoint with the rational value actually sampled. -/
theorem midpoint_eq_endpoint_add_half_width (T : ℚ) {N : ℕ} (hN : 0 < N)
    (j : Fin N) :
    (RationalGaussianDensity.midpoint T N j : ℝ) =
      uniformEndpoint T N j.val + uniformWidth T N / 2 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  unfold RationalGaussianDensity.midpoint uniformEndpoint uniformWidth
  push_cast
  field_simp
  ring

theorem abs_sub_midpoint_le_of_mem (T : ℚ) {N : ℕ} (hN : 0 < N)
    {x : ℝ} (j : Fin N) (hx : x ∈ uniformCell T N j) :
    |x - (RationalGaussianDensity.midpoint T N j : ℝ)| ≤ uniformWidth T N / 2 := by
  rw [midpoint_eq_endpoint_add_half_width T hN j, abs_le]
  have hl := hx.1
  have hu := hx.2
  rw [uniformEndpoint_succ] at hu
  constructor <;> linarith

/-- A matching actual decoder label controls the error of the actual midpoint. -/
theorem abs_sub_midpoint_le {T : ℚ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {x : ℝ} (j : Fin N) (hx : uniformBin T N x = some j) :
    |x - (RationalGaussianDensity.midpoint T N j : ℝ)| ≤ uniformWidth T N / 2 :=
  abs_sub_midpoint_le_of_mem T hN j ((uniformBin_some_iff hT hN x j).mp hx)

/-- Closed Chebyshev includes the right endpoint assigned to `none`. -/
theorem gaussian_tail_le {T : ℚ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    (gaussianReal 0 1).real (uniformBin T N ⁻¹' {none}) ≤ 1 / (T : ℝ) ^ 2 := by
  rw [uniformBin_preimage_none hT hN]
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hs : (Set.Ico (-(T : ℝ)) (T : ℝ))ᶜ ⊆ {x : ℝ | (T : ℝ) ≤ |x|} := by
    intro x hx
    change (T : ℝ) ≤ |x|
    by_contra h
    have hb := abs_lt.mp (lt_of_not_ge h)
    exact hx ⟨hb.1.le, hb.2⟩
  have hc : gaussianReal 0 1 {x : ℝ | (T : ℝ) ≤ |x|} ≤
      ENNReal.ofReal (1 / (T : ℝ) ^ 2) := by
    simpa only [integral_id_gaussianReal, variance_id_gaussianReal, id_eq, sub_zero,
      NNReal.coe_one] using
      (meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := 0) (v := 1) 2) ht)
  have hc' := ENNReal.toReal_mono (by finiteness) hc
  rw [ENNReal.toReal_ofReal (by positivity)] at hc'
  exact (measureReal_mono hs).trans hc'


/-- The raw cell mass factors through its actual conditional Gaussian mass.
The identity also holds when the conditioning mass is zero. -/
theorem gaussian_cell_mass_eq_inside_mul_conditional {T : ℚ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (j : Fin N) :
    (gaussianReal 0 1).real (uniformCell T N j) =
      (gaussianReal 0 1).real (Set.Ico (-(T : ℝ)) (T : ℝ)) *
        (cond (gaussianReal 0 1) (Set.Ico (-(T : ℝ)) (T : ℝ))).real
          (uniformCell T N j) := by
  have he := cond_mul_eq_inter (s := Set.Ico (-(T : ℝ)) (T : ℝ))
    measurableSet_Ico (uniformCell T N j) (gaussianReal 0 1)
  rw [Set.inter_eq_right.mpr (uniformCell_subset hT hN j)] at he
  have hr := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_mul, measureReal_def, mul_comm] using hr.symm

private theorem halfL1_scale_le {J : Type*} [Fintype J]
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (r q : J → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hqsum : ∑ j, q j = 1) :
    (1 / 2 : ℝ) * ((1 - c) + ∑ j, |c * r j - q j|) ≤
      (1 - c) + (1 / 2 : ℝ) * ∑ j, |r j - q j| := by
  have hpoint (j : J) :
      |c * r j - q j| ≤ c * |r j - q j| + (1 - c) * q j := by
    calc
      _ = |c * (r j - q j) - (1 - c) * q j| := by congr 1; ring
      _ ≤ |c * (r j - q j)| + |(1 - c) * q j| := abs_sub _ _
      _ = _ := by
        rw [abs_mul, abs_of_nonneg hc0, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr hc1), abs_of_nonneg (hq j)]
  have hsum : (∑ j, |c * r j - q j|) ≤
      c * (∑ j, |r j - q j|) + (1 - c) := by
    calc
      _ ≤ ∑ j, (c * |r j - q j| + (1 - c) * q j) :=
        Finset.sum_le_sum (fun j _ => hpoint j)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hqsum, mul_one]
  have hn : 0 ≤ ∑ j, |r j - q j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hm := mul_le_mul_of_nonneg_right hc1 hn
  nlinarith

/-- Raw one-coordinate mismatch is bounded by the real tail mass plus the
conditional finite-label half-L1 distance to the actual decoder law. No
positive-conditioning-mass premise is hidden in the algebraic reduction. -/
theorem oneCoordinateMismatch_le_tail_add_conditional
    {T : ℚ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) :
    CommonGaussianBitCoupling.oneCoordinateMismatch C b (uniformBin T N) ≤
      (gaussianReal 0 1).real (uniformBin T N ⁻¹' {none}) +
        (1 / 2 : ℝ) * ∑ j : Fin N,
          |(cond (gaussianReal 0 1) (Set.Ico (-(T : ℝ)) (T : ℝ))).real
              (uniformCell T N j) - (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass C b j : ℝ)| := by
  have hc0 : 0 ≤ (gaussianReal 0 1).real (Set.Ico (-(T : ℝ)) (T : ℝ)) :=
    measureReal_nonneg
  have hc1 : (gaussianReal 0 1).real (Set.Ico (-(T : ℝ)) (T : ℝ)) ≤ 1 := by
    calc
      _ ≤ (gaussianReal 0 1).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  have hq (j : Fin N) : (0 : ℝ) ≤ (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass C b j : ℝ) := by
    exact_mod_cast Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass_nonneg C b j
  have hqsum : (∑ j : Fin N, (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass C b j : ℝ)) = 1 := by
    exact_mod_cast Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass_sum C b
  unfold CommonGaussianBitCoupling.oneCoordinateMismatch
  simp_rw [uniformBin_preimage_some hT hN, uniformBin_preimage_none hT hN,
    probReal_compl_eq_one_sub measurableSet_Ico,
    gaussian_cell_mass_eq_inside_mul_conditional hT hN]
  exact halfL1_scale_le _ hc0 hc1 _ _ hq hqsum

/-- The tail term in the mismatch reduction has the proved Chebyshev bound. -/
theorem oneCoordinateMismatch_le_inv_sq_add_conditional
    {T : ℚ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (C : Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.RationalCDF N) (b : ℕ) :
    CommonGaussianBitCoupling.oneCoordinateMismatch C b (uniformBin T N) ≤
      1 / (T : ℝ) ^ 2 +
        (1 / 2 : ℝ) * ∑ j : Fin N,
          |(cond (gaussianReal 0 1) (Set.Ico (-(T : ℝ)) (T : ℝ))).real
              (uniformCell T N j) - (Qatlib.Concepts.FairRandomBits.RationalReject.DyadicCategoricalSampling.outputMass C b j : ℝ)| :=
  (oneCoordinateMismatch_le_tail_add_conditional hT hN C b).trans
    (add_le_add (gaussian_tail_le hT hN) le_rfl)

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.UniformGaussianBins

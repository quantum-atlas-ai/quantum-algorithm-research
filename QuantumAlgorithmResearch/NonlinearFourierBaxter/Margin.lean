import QuantumAlgorithmResearch.NonlinearFourierBaxter.CircleSeries
import Mathlib.Analysis.Polynomial.Fourier

open scoped Polynomial BigOperators
open Finset Polynomial

namespace L19

noncomputable section

/-- The nonnegative Fourier coefficients of an analytic polynomial. -/
def polynomialCoeffs (p : ℂ[X]) (j : ℤ) : ℂ :=
  if 0 ≤ j then p.coeff j.natAbs else 0

private def ternaryPoly : ℕ → ℂ[X]
  | 0 => 1
  | v + 1 =>
    let d := 3 ^ v
    let P := ternaryPoly v
    P + P * X ^ d - P * X ^ (2 * d)

private theorem ternary_coeff (v j : ℕ) :
    ‖(ternaryPoly v).coeff j‖ = if j < 3 ^ v then 1 else 0 := by
  induction v generalizing j with
  | zero =>
    by_cases hj : j = 0
    · simp [hj, ternaryPoly]
    · have hn : ¬j < 1 := by omega
      simp [ternaryPoly, coeff_one, hj, hn]
  | succ v ih =>
    let d := 3 ^ v
    have hd : 0 < d := by positivity
    have hz (k : ℕ) (hk : d ≤ k) : (ternaryPoly v).coeff k = 0 := by
      apply norm_eq_zero.mp
      simpa [d, not_lt_of_ge hk] using ih k
    rw [show 3 ^ (v + 1) = 3 * d by simp [d, pow_succ, Nat.mul_comm]]
    simp only [ternaryPoly, coeff_sub, coeff_add, coeff_mul_X_pow']
    change ‖(ternaryPoly v).coeff j +
      (if d ≤ j then (ternaryPoly v).coeff (j - d) else 0) -
      (if 2 * d ≤ j then (ternaryPoly v).coeff (j - 2 * d) else 0)‖ = _
    by_cases h₁ : j < d
    · have h₂ : ¬2 * d ≤ j := by omega
      have h₃ : j < 3 * d := by omega
      simpa [not_le_of_gt h₁, h₂, h₃, d, h₁] using ih j
    · have h₁' : d ≤ j := by omega
      by_cases h₂ : j < 2 * d
      · have h₃ : j < 3 * d := by omega
        have hk : j - d < d := by omega
        have hk' : j - d < 3 ^ v := hk
        simp [h₁', not_le_of_gt h₂, h₃, hz j h₁', ih, hk']
      · have h₂' : 2 * d ≤ j := by omega
        have hk : d ≤ j - d := by omega
        have he : (j - 2 * d < 3 ^ v) ↔ j < 3 * d := by
          change (j - 2 * d < d) ↔ _
          omega
        simp [h₁', h₂', hz j h₁', hz (j - d) hk, ih, he]

private theorem ternary_factor (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 + z - z ^ 2‖ ≤ 5 / 2 := by
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have he : 1 + z - z ^ 2 = z * (1 + star z - z) := by
    linear_combination -hzz
  rw [he, norm_mul, hz, one_mul]
  have hre : (1 + star z - z).re = 1 := by simp
  have him : (1 + star z - z).im = -2 * z.im := by
    simp
    ring
  have hsq : ‖1 + star z - z‖ ^ 2 = 1 + 4 * z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hi := Complex.abs_im_le_norm z
  rw [hz, abs_le] at hi
  nlinarith [norm_nonneg (1 + star z - z), mul_nonneg (sub_nonneg.mpr hi.1)
    (sub_nonneg.mpr hi.2)]

private theorem ternary_bound (v : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(ternaryPoly v).eval z‖ ≤ (5 / 2 : ℝ) ^ v := by
  induction v with
  | zero => simp [ternaryPoly]
  | succ v ih =>
    have he : (ternaryPoly (v + 1)).eval z =
        (ternaryPoly v).eval z * (1 + z ^ (3 ^ v) - (z ^ (3 ^ v)) ^ 2) := by
      simp only [ternaryPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_X,
        pow_mul' z 2 (3 ^ v)]
      ring
    rw [he, norm_mul, pow_succ]
    exact mul_le_mul ih (ternary_factor _ (by rw [norm_pow, hz, one_pow]))
      (norm_nonneg _) (pow_nonneg (by norm_num) _)

/-- An analytic polynomial can have prescribed absolute Fourier mass and
arbitrarily small uniform boundary norm. -/
theorem polynomial_small_boundary (M σ : ℝ) (hM : 0 ≤ M) (hσ : 0 < σ) :
    ∃ p : ℂ[X], Summable (fun j => ‖polynomialCoeffs p j‖) ∧
      (∑' j, ‖polynomialCoeffs p j‖) = M ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ σ := by
  obtain ⟨v, hv⟩ := exists_pow_lt_of_lt_one (div_pos hσ (show 0 < M + 1 by linarith))
    (by norm_num : (5 / 6 : ℝ) < 1)
  let d := 3 ^ v
  let c : ℝ := M / d
  let p := C (c : ℂ) * ternaryPoly v
  have hd : 0 < d := by positivity
  have hc : 0 ≤ c := by positivity
  have hcoeff (j : ℤ) : ‖polynomialCoeffs p j‖ =
      if 0 ≤ j ∧ j < d then c else 0 := by
    by_cases hj : 0 ≤ j
    · lift j to ℕ using hj
      have hlt : (j : ℤ) < (3 : ℤ) ^ v ↔ j < 3 ^ v := by exact_mod_cast Iff.rfl
      simp [p, polynomialCoeffs, coeff_C_mul, Complex.norm_real, abs_of_nonneg hc, ternary_coeff,
        d, hlt]
    · simp [polynomialCoeffs, hj]
  let s := (range d).map ⟨(fun j : ℕ => (j : ℤ)), Nat.cast_injective⟩
  have hs (j : ℤ) : j ∈ s ↔ 0 ≤ j ∧ j < d := by
    simp only [s, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by positivity, by exact_mod_cast hi⟩
    · rintro ⟨hj, hlt⟩
      lift j to ℕ using hj
      exact ⟨j, by exact_mod_cast hlt, rfl⟩
  have hzero (j : ℤ) (hj : j ∉ s) : ‖polynomialCoeffs p j‖ = 0 := by
    simp [hcoeff, mt (hs j).mpr hj]
  refine ⟨p, summable_of_ne_finset_zero hzero, ?_, ?_⟩
  · rw [tsum_eq_sum hzero]
    simp_rw [hcoeff, ← hs]
    rw [sum_congr rfl (fun j hj => ite_eq_left hj), sum_const, card_map, card_range, nsmul_eq_mul]
    dsimp [c]
    field_simp
  · intro z hz
    simp only [p, eval_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    calc
      _ ≤ c * (5 / 2 : ℝ) ^ v :=
        mul_le_mul_of_nonneg_left (ternary_bound v z hz) hc
      _ = M * (5 / 6 : ℝ) ^ v := by
        change M / ((3 ^ v : ℕ) : ℝ) * (5 / 2 : ℝ) ^ v = _
        rw [Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
        norm_num
      _ ≤ σ := by
        have h := mul_lt_mul_of_pos_right hv (show 0 < M + 1 by linarith)
        rw [div_mul_cancel₀ _ (by positivity)] at h
        have hp : 0 ≤ (5 / 6 : ℝ) ^ v := by positivity
        nlinarith

/-- The analytic polynomial witnesses a prescribed positive pointwise margin
for its reflection symbol. -/
theorem polynomial_fixed_margin (η M : ℝ) (hη : η < 1) (hM : 0 ≤ M) :
    ∃ p : ℂ[X], Summable (fun j => ‖polynomialCoeffs p j‖) ∧
      (∑' j, ‖polynomialCoeffs p j‖) = M ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ 1 - η :=
  polynomial_small_boundary M (1 - η) hM (sub_pos.mpr hη)

/-- The absolute coefficient sequence of a polynomial evaluates on the
boundary to the polynomial itself. -/
theorem circleSeries_polynomialCoeffs (p : ℂ[X])
    (hp : Summable fun j => ‖polynomialCoeffs p j‖) :
    circleSeries (polynomialCoeffs p) = p.toAddCircle := by
  have h : fourierCoeff p.toAddCircle = polynomialCoeffs p :=
    funext (Polynomial.fourierCoeff_toAddCircle p)
  have hs : Summable (fourierCoeff p.toAddCircle) := h.symm ▸ hp.of_norm
  simpa only [circleSeries, h] using (hasSum_fourier_series_of_summable hs).tsum_eq

/-- The fixed pointwise margin holds for the same coefficient sequence used
by the weighted Wiener inverse with unit weight. -/
theorem polynomial_wiener_fixed_margin (η M : ℝ) (hη : η < 1) (hM : 0 ≤ M) :
    ∃ p : ℂ[X], Summable (inputMass Weight.unweighted (polynomialCoeffs p)) ∧
      wienerNorm Weight.unweighted (polynomialCoeffs p) = M ∧
      ∀ z : Boundary, ‖circleSeries (polynomialCoeffs p) z‖ ≤ 1 - η := by
  obtain ⟨p, hs, hm, hp⟩ := polynomial_fixed_margin η M hη hM
  refine ⟨p, ?_, ?_, fun z => ?_⟩
  · exact hs.congr fun j => by simp [inputMass, Weight.unweighted]
  · simpa [wienerNorm, inputMass, Weight.unweighted] using hm
  · rw [circleSeries_polynomialCoeffs p hs]
    let Z : C(Boundary, ℂ) := { toFun := fun c => c.toCircle }
    change ‖(ContinuousMap.evalAlgHom ℂ ℂ z) (Polynomial.aeval Z p)‖ ≤ _
    rw [← AlgHom.comp_apply, ← Polynomial.aeval_algHom]
    change ‖Polynomial.aeval (AddCircle.toCircle z : ℂ) p‖ ≤ _
    rw [Polynomial.aeval_def, Algebra.algebraMap_self, ← Polynomial.eval]
    exact hp _ (Circle.norm_coe _)

end

end L19

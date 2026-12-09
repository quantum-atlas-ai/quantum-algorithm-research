import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicRealPart
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPHalfRealPartRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G150: complete frozen contract, not a weakened local specialization.
example :
  ∀ (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar),
    4 * (2 ^ k) ^ 2 * (s + 1) <
      (generalFloorIntegerKernelsPipeline d k s v t1 t2 t3 t4 x).expTerms := gaussian_current_exp_work_lower

-- G151: complete frozen contract, not a weakened local specialization.
example :
  ∀ (k : ℕ) (f : Fin (2 ^ k) → ℂ) (B : ℝ), 0 ≤ B →
    (∀ j, (f j).im = 0) → (∀ j, ‖f j‖ ≤ B) →
    ∀ j, |((sampleHalfProjectionRun k f).1 j).re| ≤ B := gaussian_half_real_bound

-- G152: complete frozen contract, not a weakened local specialization.
example :
  ∀ (T : GaussianTableFamily), GaussianTableFamilyAccurate T →
    ∀ (d k s v : ℕ) (input : GaussianDyadicInput d), d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    ∀ j : Fin (2 ^ k),
      (gaussianScalarDecode (gaussianCompactPrecisions k s v).half
        (gaussianFamilyExpInputs T d k s v input)[j.val]).re ≤ (s : ℝ) + 2 := gaussian_family_exp_real_bound

-- G153: complete frozen contract, not a weakened local specialization.
example :
  ∀ (z w : ℂ) (B E : ℝ), z.re ≤ B → ‖w - z‖ ≤ E → E ≤ 1 →
    ‖Complex.exp w - Complex.exp z‖ ≤ 2 * Real.exp B * E := gaussian_exp_error_of_real_bound

-- G154: complete frozen contract, not a weakened local specialization.
example :
  ∀ (k : ℕ) (f : Fin (2 ^ (k + 1)) → ℂ), (∀ i, (f i).im = 0) →
    ∀ j : Fin (2 ^ (k + 1)),
      2 * ((sampleHalfProjectionRun (k + 1) f).1 j).re = (f j).re +
        ((radixTwoNormalisedFourier (k + 1) f).1 (Fin.ofNat (2 ^ (k + 1)) (2 ^ k)) *
          Complex.exp ((Real.pi * j.val : ℝ) * Complex.I)).re := gaussian_half_real_nyquist

-- G155: complete frozen contract, not a weakened local specialization.
example :
  ∀ (d k s b : ℕ) (p : Fin (d + 1) → ℂ),
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    ∀ (j : Fin (2 ^ k)) (w : ℂ),
      ‖w - (sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j‖ ≤
        1 / (2 : ℝ) ^ (b + 2 * (s + 1) + 3) →
      ‖Complex.exp w - Complex.exp ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j)‖ ≤
        (1 / 4 : ℝ) / (2 : ℝ) ^ b := gaussian_floor_exp_local_budget

-- Full Nyquist makes the real-part bound sharp on this actual two-point FFT.
example : ((sampleHalfProjectionRun 1 ![(1 : ℂ), -1]).1 0).re = 1 := by
  norm_num [sampleHalfProjectionRun, radixTwoNormalisedFourier, radixTwoPositiveFourier, radixTwoFourier]
example : ((sampleHalfProjectionRun 0 (fun _ => (2 : ℂ))).1 0).re = 1 := by
  norm_num [sampleHalfProjectionRun, radixTwoNormalisedFourier, radixTwoPositiveFourier, radixTwoFourier]
example (k : ℕ) (j : Fin (2 ^ k)) :
    |((sampleHalfProjectionRun k (fun _ => (0 : ℂ))).1 j).re| ≤ 0 :=
  gaussian_half_real_bound k (fun _ => 0) 0 (by norm_num) (by simp) (by simp) j

private def finiteInput : GaussianDyadicInput 1 := ⟨1, ![1, 0], ![0, 1]⟩
private theorem finite_eval (z : ℂ) :
    (generalFloorInput (gaussianDyadicDecode finiteInput)).eval z = (1 + Complex.I * z) / 2 := by
  apply Complex.ext <;>
    norm_num [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
      Fin.sum_univ_succ, gaussianDyadicDecode, finiteInput, Complex.mul_re, Complex.mul_im] <;> ring
private theorem finite_circle (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode finiteInput)).eval z‖ ≤ 1 := by
  rw [finite_eval, norm_div, Complex.norm_ofNat]
  have h := norm_add_le (1 : ℂ) (Complex.I * z)
  simp only [norm_mul, norm_one, Complex.norm_I, hz, mul_one] at h
  apply (div_le_one (by norm_num)).mpr
  linarith
example : ‖(generalFloorInput (gaussianDyadicDecode finiteInput)).eval (-Complex.I)‖ = 1 := by
  rw [finite_eval]
  norm_num

-- Actual finite non-real saturated input, internally generated direct tables.
example (k s v : ℕ) (hfit : 2 ≤ 2 ^ k) (j : Fin (2 ^ k)) :
    (gaussianScalarDecode (gaussianCompactPrecisions k s v).half
      (gaussianFamilyExpInputs gaussianDirectTwiddles 1 k s v finiteInput)[j.val]).re ≤ (s : ℝ) + 2 :=
  gaussian_family_exp_real_bound gaussianDirectTwiddles gaussian_direct_family_accurate
    1 k s v finiteInput hfit finite_circle j

-- Exponential amplitude of those actual inputs uses real part, not full norm.
example (k s v : ℕ) (hfit : 2 ≤ 2 ^ k) (j : Fin (2 ^ k)) :
    ‖Complex.exp (gaussianScalarDecode (gaussianCompactPrecisions k s v).half
      (gaussianFamilyExpInputs gaussianDirectTwiddles 1 k s v finiteInput)[j.val])‖ ≤ Real.exp ((s : ℝ) + 2) := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr (gaussian_family_exp_real_bound gaussianDirectTwiddles
    gaussian_direct_family_accurate 1 k s v finiteInput hfit finite_circle j)

-- The same statement applies independently to the retained older generator.
example (k s v : ℕ) (hfit : 2 ≤ 2 ^ k) (j : Fin (2 ^ k)) :
    (gaussianScalarDecode (gaussianCompactPrecisions k s v).half
      (gaussianFamilyExpInputs gaussianArrayTwiddles 1 k s v finiteInput)[j.val]).re ≤ (s : ℝ) + 2 :=
  gaussian_family_exp_real_bound gaussianArrayTwiddles gaussian_array_family_accurate
    1 k s v finiteInput hfit finite_circle j

-- A concrete perturbation of the original benchmark consumes the new budget.
example (k s b : ℕ) (j : Fin (2 ^ k)) :
    let z := (sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode finiteInput))).1 j
    let E := 1 / (2 : ℝ) ^ (b + 2 * (s + 1) + 3)
    ‖Complex.exp (z + E) - Complex.exp z‖ ≤ (1 / 4 : ℝ) / (2 : ℝ) ^ b := by
  dsimp only
  apply gaussian_floor_exp_local_budget 1 k s b (gaussianDyadicDecode finiteInput) finite_circle
  simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]

-- Parameter inspection does not run the enormous sufficient-grid pipeline.
example : gaussianSqrtGrid 1 5 = 29 ∧ (gaussianCompactPrecisions 29 5 9).last = 6442451019 ∧
    gaussianExpTerms (2 ^ 29 * (5 + 1) + 1) (6442451019 + 2) = 23622320241 := by decide
example : 20 + 2 * (5 + 1) + 3 = 35 ∧ 20 + 2 * (2 ^ 29 * (5 + 1)) + 4 = 6442450968 := by decide

#print axioms gaussian_current_exp_work_lower
#print axioms gaussian_half_real_bound
#print axioms gaussian_family_exp_real_bound
#print axioms gaussian_exp_error_of_real_bound
#print axioms gaussian_half_real_nyquist
#print axioms gaussian_floor_exp_local_budget

-- The sensitivity result is used on the same finite third FFT, not only
-- an artificial perturbation of the mathematical benchmark.
example (k s v : ℕ) (hfit : 2 ≤ 2 ^ k) (j : Fin (2 ^ k)) :
    ‖Complex.exp (gaussianScalarDecode (gaussianCompactPrecisions k s v).half
        (gaussianFamilyExpInputs gaussianDirectTwiddles 1 k s v finiteInput)[j.val]) -
      Complex.exp ((sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode finiteInput))).1 j)‖ ≤
      (1 / 4 : ℝ) / (2 : ℝ) ^ (gaussianCompactPrecisions k s v).last :=
  gaussian_family_exp_sensitivity gaussianDirectTwiddles gaussian_direct_family_accurate
    1 k s v finiteInput hfit finite_circle j
#print axioms gaussian_family_exp_sensitivity

end Qatlib.Tests.QSPHalfRealPartRegression

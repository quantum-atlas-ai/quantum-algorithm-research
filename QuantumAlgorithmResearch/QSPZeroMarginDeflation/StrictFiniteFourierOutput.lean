import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteFourierExp
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! The original normalization cancels exactly, even with zero floor. The
actual finite last array approximates the same original output polynomial. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

theorem strict_finite_unscaled_coefficients (d k s : ℕ) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1-1/(2:ℝ)^s)
    (j : Fin (2 ^ k)) :
    (radixTwoNormalisedFourier k (fun l => Complex.exp
      ((sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 l))).1 j =
        (generalFloorRun p 0 k).coefficients j := by
  let η : ℝ := 0
  let M := generalFloorScale p
  let L := strictFiniteLogReference k p
  let A : Fin (2 ^ k) → ℂ := fun l =>
    ((Real.log ((generalFloorRun p η k).profileSamples l).re : ℝ) : ℂ)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have hlogs : A = fun l => L l + (-(Real.log M : ℂ)) := by
    funext l
    let z := (Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ l.val
    have hz : ‖z‖ = 1 := by dsimp [z]; rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hF : 0 < 1 + η - ‖(generalFloorInput p).eval z‖ ^ 2 := by
      have hg := (strict_finite_true_gap s _ (hP z hz)).1
      have hδ : 0 < 1/(2:ℝ)^s := by positivity
      dsimp only [η]
      linarith
    change ((Real.log ((1 + η - Complex.normSq ((generalFloorRun p 0 k).inputSamples l)) / M) : ℝ) : ℂ) = _
    rw [general_floor_input_samples d k p hfit l, Complex.normSq_eq_norm_sq,
      Real.log_div hF.ne' hM.ne']
    push_cast
    dsimp only [L,strictFiniteLogReference,η,z]
    simp only [add_zero,sub_eq_add_neg]
  have hsamples : (fun l => (Real.sqrt M : ℂ) * Complex.exp ((sampleHalfProjectionRun k A).1 l)) =
      fun l => Complex.exp ((sampleHalfProjectionRun k L).1 l) := by
    funext l
    rw [hlogs, gaussian_half_projection_add_constant, gaussian_exp_scale_cancel M hM]
  change (radixTwoNormalisedFourier k (fun l => Complex.exp ((sampleHalfProjectionRun k L).1 l))).1 j =
    (Real.sqrt M : ℂ) * (radixTwoNormalisedFourier k
      (fun l => Complex.exp ((sampleHalfProjectionRun k A).1 l))).1 j
  rw [← gaussian_normalised_fft_mul, hsamples]


/-- G502: original zero-floor coefficients and all-circle arithmetic error. -/
theorem strict_finite_output_error (d k u v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d+1 ≤ 2^k)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) :
    let a := (strictFiniteFourierRun d k u v input).output
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
    (∀ i : Fin (d+1), ‖(generalFloorOutput (gaussianDyadicDecode input) 0 k).coeff i.val -
      gaussianDyadicDecode a i‖ ≤ 1/(2:ℝ)^(v+k)) ∧
    (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode a)).eval z -
      (generalFloorOutput (gaussianDyadicDecode input) 0 k).eval z‖ ≤ (d+1:ℕ)/(2:ℝ)^(v+k)) := by
  let a := (strictFiniteFourierRun d k u v input).output
  let Q := generalFloorOutput (gaussianDyadicDecode input) 0 k
  have he (i : Fin (d+1)) : ‖Q.coeff i.val - gaussianDyadicDecode a i‖ ≤ 1/(2:ℝ)^(v+k) := by
    have h := strict_finite_fourier_error d k u v input hfit hP (Fin.ofNat (2^k) i.val)
    rw [strict_finite_unscaled_coefficients d k u (gaussianDyadicDecode input) hfit hP] at h
    rw [show Q.coeff i.val = (generalFloorRun (gaussianDyadicDecode input) 0 k).coefficients
      (Fin.ofNat (2^k) i.val) from general_floor_output_coeff d k _ _ i,norm_sub_rev]
    exact h
  have hsum : (∑ i : Fin (d+1), ‖Q.coeff i.val-gaussianDyadicDecode a i‖) ≤ (d+1:ℕ)/(2:ℝ)^(v+k) := by
    calc
      _ ≤ ∑ _i : Fin (d+1), 1/(2:ℝ)^(v+k) := Finset.sum_le_sum (fun i _ => he i)
      _ = _ := by simp [div_eq_mul_inv]
  refine ⟨laurentCoefficientPolynomial_degree _,he,?_⟩
  intro z hz
  have hh := general_input_circle_error d (fun i => Q.coeff i.val) (gaussianDyadicDecode a) z hz
  have hd : Q.natDegree ≤ d := (general_floor_run_cost d k _ 0).2.2.2.2
  rw [general_floor_input_of_coefficients d Q hd] at hh
  simpa only [norm_sub_rev] using hh.trans hsum

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

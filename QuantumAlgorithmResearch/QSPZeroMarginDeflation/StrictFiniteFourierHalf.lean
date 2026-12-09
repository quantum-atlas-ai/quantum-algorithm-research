import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteFourierModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteLog
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! All three finite FFTs consume actual zero-floor logs. The full Nyquist
weight remains unchanged; real-part control does not introduce an N factor. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem strict_finite_log_reference_norm (d k u : ℕ) (p : Fin (d+1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1-1/(2:ℝ)^u)
    (j : Fin (2^k)) : ‖strictFiniteLogReference k p j‖ ≤ ((u+1:ℕ):ℝ) := by
  simp only [strictFiniteLogReference,Complex.norm_real,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one]
  exact (strict_finite_log_bound u _ (hP _ (by rw [norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow]))).2.2

theorem strict_finite_half_real_bound (d k u : ℕ) (p : Fin (d+1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1-1/(2:ℝ)^u)
    (j : Fin (2^k)) : |((sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j).re| ≤ (u:ℝ)+1 := by
  exact gaussian_half_real_bound k (strictFiniteLogReference k p) ((u:ℝ)+1) (by positivity)
    (fun _ => Complex.ofReal_im _) (fun l => by
      simpa only [Nat.cast_add,Nat.cast_one] using strict_finite_log_reference_norm d k u p hP l) j

theorem strict_finite_second_error (d k u w : ℕ) (input : GaussianDyadicInput d)
    (hfit : d+1 ≤ 2^k)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) :
    let r := gaussianFFTPrecision k (u+1) w
    let b := gaussianFFTPrecision k (u+1) r
    ∀ j : Fin (2^k), ‖gaussianScalarDecode (b+k) (strictFiniteHalfRun d k u w input).second.values[j.val] -
      (radixTwoNormalisedFourier k (strictFiniteLogReference k (gaussianDyadicDecode input))).1 j‖ ≤ 1/(2:ℝ)^(r+k) := by
  dsimp only
  let r := gaussianFFTPrecision k (u+1) w
  let b := gaussianFFTPrecision k (u+1) r
  let logs := strictFiniteLogRun d k u b input
  have he (i : Fin (2^k)) : ‖gaussianScalarDecode b logs.values[i.val] -
      strictFiniteLogReference k (gaussianDyadicDecode input) i‖ ≤ 2/(2:ℝ)^b :=
    ((strict_finite_log_run_certificate d k u b input hfit hP).2 i).2.2.2.2
  intro j
  exact (gaussian_dyadic_fft_precision k (u+1) r (gaussianDirectTwiddles b k)
    (fun i => logs.values[i.val]) (strictFiniteLogReference k (gaussianDyadicDecode input))
    (strict_finite_log_reference_norm d k u _ hP) he
    (fun l i => (gaussian_direct_twiddles_error b k l i).1) j).2.2

/-- G499: the actual third finite transform approximates the original half log. -/
theorem strict_finite_half_error (d k s u : ℕ) (input : GaussianDyadicInput d)
    (hfit : d+1 ≤ 2^k)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^s) :
    let r := strictFiniteHalfRun d k s u input
    ∀ j : Fin (2^k), ‖gaussianScalarDecode r.precision r.third.values[j.val] -
      (sampleHalfProjectionRun k (strictFiniteLogReference k (gaussianDyadicDecode input))).1 j‖ ≤ 1/(2:ℝ)^u := by

  dsimp only
  let r := gaussianFFTPrecision k (s + 1) u
  let b := gaussianFFTPrecision k (s + 1) r
  let c := b + k + 1
  let second := (strictFiniteHalfRun d k s u input).second
  let L := strictFiniteLogReference k (gaussianDyadicDecode input)
  let coeff := (radixTwoNormalisedFourier k L).1
  let bins := gaussianHalfBins k second.values
  let f := gaussianHalfReference k coeff
  let D : ℝ := 2 / (2 : ℝ) ^ r
  intro j
  have hcb : r ≤ c := by dsimp [c, b, gaussianFFTPrecision]; omega
  have hc : 1 ≤ c := by dsimp [c]; omega
  have hlocal : 2 / (2 : ℝ) ^ c ≤ D := gaussian_round_budget_mono r c hcb
  have hprev : 1 / (2 : ℝ) ^ (r + k) ≤ D := by
    calc
      _ ≤ 1 / (2 : ℝ) ^ r := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (by positivity)
  have he (i : Fin (2 ^ k)) : ‖gaussianScalarDecode c bins[i.val] - f i‖ ≤ D := by
    rw [show c = (b + k) + 1 from rfl, gaussian_half_bins_exact]
    exact (gaussian_half_reference_error k (fun l => gaussianScalarDecode (b + k) second.values[l.val])
      coeff (1 / (2 : ℝ) ^ (r + k)) (by positivity)
      (strict_finite_second_error d k s u input hfit hP) i).trans hprev
  have hf : ∀ i, ‖f i‖ ≤ ((s + 1 : ℕ) : ℝ) :=
    gaussian_half_reference_norm k coeff (s + 1 : ℕ) (by positivity)
      (gaussian_normalised_fft_norm k L (s + 1 : ℕ) (strict_finite_log_reference_norm d k s (gaussianDyadicDecode input) hP))
  have h := gaussian_dyadic_positive_fft_error c k (gaussianDirectTwiddles c k) (fun i => bins[i.val]) f
    (s + 1 : ℕ) D hc (by positivity) (by dsimp [D]; positivity) hf he (fun l i => (gaussian_direct_twiddles_error c k l i).1) j
  apply h.trans
  calc
    _ ≤ (3 : ℝ) ^ k * (D + (k : ℝ) * (((s + 1 : ℕ) : ℝ) + 1) * D) := by
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact add_le_add (le_refl D) (mul_le_mul_of_nonneg_left hlocal
        (by positivity : 0 ≤ (k : ℝ) * (((s + 1 : ℕ) : ℝ) + 1)))
    _ ≤ _ := gaussian_fft_precision_budget k (s + 1) u

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

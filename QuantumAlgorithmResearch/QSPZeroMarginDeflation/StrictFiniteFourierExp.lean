import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteFourierHalf
import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Real-part-sensitive finite split exponentials and the actual last FFT. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem strict_finite_exp_local_budget (d k s b : ℕ) (p : Fin (d + 1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1-1/(2:ℝ)^s)
    (j : Fin (2 ^ k)) (w : ℂ)
    (hw : ‖w - (sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j‖ ≤
      1 / (2 : ℝ) ^ (b + 2 * (s + 1) + 3)) :
    ‖Complex.exp w - Complex.exp ((sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j)‖ ≤
      (1 / 4 : ℝ) / (2 : ℝ) ^ b := by
  let z := (sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j
  let E := 1 / (2 : ℝ) ^ (b + 2 * (s + 1) + 3)
  have hz : z.re ≤ ((s + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (abs_le.mp (strict_finite_half_real_bound d k s p hP j)).2
  have hE : E ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  apply (gaussian_exp_error_of_real_bound z w (s + 1 : ℕ) E hz hw hE).trans
  calc
    _ ≤ 2 * ((2 : ℝ) ^ (2 * (s + 1))) * E := by
      gcongr
      exact gaussian_exp_nat_real_bound (s + 1)
    _ = _ := by
      dsimp only [E]
      rw [pow_add, pow_add]
      norm_num
      field_simp
      ring

theorem strict_finite_split_of_half_approx (d k s a b : ℕ) (p : Fin (d + 1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1-1/(2:ℝ)^s)
    (j : Fin (2 ^ k)) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode a x - (sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j‖ ≤
      1 / (2 : ℝ) ^ (b + 2 * (s + 1) + 3)) :
    ‖gaussianScalarDecode b (gaussianSplitExp a x (s + 2) b) -
      Complex.exp ((sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j)‖ ≤
      3 / (2 : ℝ) ^ b := by
  let z := (sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j
  have hE : 1 / (2 : ℝ) ^ (b + 2 * (s + 1) + 3) ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have h := gaussian_real_abs_transfer (gaussianScalarDecode a x) z ((s : ℝ) + 1) _
    (strict_finite_half_real_bound d k s p hP j) hx
  have habs : |(gaussianScalarDecode a x).re| ≤ ((s + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hlocal := gaussian_split_exp_error a (s + 2) b x habs
  have htransport := strict_finite_exp_local_budget d k s b p hP j (gaussianScalarDecode a x) hx
  calc
    _ ≤ ‖gaussianScalarDecode b (gaussianSplitExp a x (s + 2) b) - Complex.exp (gaussianScalarDecode a x)‖ +
      ‖Complex.exp (gaussianScalarDecode a x) - Complex.exp z‖ := by
        simpa only [dist_eq_norm] using dist_triangle
          (gaussianScalarDecode b (gaussianSplitExp a x (s + 2) b))
          (Complex.exp (gaussianScalarDecode a x)) (Complex.exp z)
    _ ≤ 2 / (2 : ℝ) ^ b + (1 / 4 : ℝ) / 2 ^ b := add_le_add hlocal htransport
    _ = (9 / 4 : ℝ) / 2 ^ b := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)



/-- G500: actual finite exponential array, not a reference sample provider. -/
theorem strict_finite_exp_error (d k u v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d+1 ≤ 2^k)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) :
    let P := gaussianOptimizedPrecisions k u v
    let r := strictFiniteFourierRun d k u v input
    ∀ j : Fin (2^k), ‖gaussianScalarDecode P.last r.samples[j.val] -
      Complex.exp ((sampleHalfProjectionRun k (strictFiniteLogReference k (gaussianDyadicDecode input))).1 j)‖ ≤ 3/(2:ℝ)^P.last := by
  dsimp only [strictFiniteFourierRun]
  simp only [Vector.getElem_map]
  intro j
  exact strict_finite_split_of_half_approx d k u _ _ (gaussianDyadicDecode input) hP j _
    (strict_finite_half_error d k u _ input hfit hP j)

/-- G501: every returned fourth-transform entry approximates the same raw log chain. -/
theorem strict_finite_fourier_error (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d+1 ≤ 2^k)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^s) :
    let P := gaussianOptimizedPrecisions k s v
    let r := strictFiniteFourierRun d k s v input
    ∀ j : Fin (2^k), ‖gaussianScalarDecode (P.last+k) r.fourth.values[j.val] -
      (radixTwoNormalisedFourier k (fun l => Complex.exp
        ((sampleHalfProjectionRun k (strictFiniteLogReference k (gaussianDyadicDecode input))).1 l))).1 j‖ ≤ 1/(2:ℝ)^(v+k) := by
  dsimp only
  let P := gaussianOptimizedPrecisions k s v
  let M := 2 ^ (2 * (s + 1))
  let b₀ := gaussianFFTPrecision k M v
  let samples := (strictFiniteFourierRun d k s v input).samples
  let f : Fin (2 ^ k) → ℂ := fun l => Complex.exp
    ((sampleHalfProjectionRun k (strictFiniteLogReference k (gaussianDyadicDecode input))).1 l)
  have hlast : P.last = b₀ + 1 := by
    dsimp only [P, gaussianOptimizedPrecisions, b₀, gaussianFFTPrecision, M]
    rw [gaussian_size_pow_add_one _ (by omega)]
    omega
  have hf (j : Fin (2 ^ k)) : ‖f j‖ ≤ (M : ℝ) := by
    dsimp only [f]
    rw [Complex.norm_exp]
    calc
      _ ≤ Real.exp ((s + 1 : ℕ) : ℝ) := Real.exp_le_exp.mpr
        ((le_abs_self _).trans (by simpa only [Nat.cast_add, Nat.cast_one] using
          strict_finite_half_real_bound d k s (gaussianDyadicDecode input) hP j))
      _ ≤ _ := by simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using gaussian_exp_nat_real_bound (s + 1)
  have he (j : Fin (2 ^ k)) : ‖gaussianScalarDecode P.last samples[j.val] - f j‖ ≤ 2 / (2 : ℝ) ^ b₀ := by
    have h := strict_finite_exp_error d k s v input hfit hP j
    change ‖gaussianScalarDecode P.last samples[j.val] - f j‖ ≤ 3 / (2 : ℝ) ^ P.last at h
    apply h.trans
    rw [hlast, pow_succ]
    have hp : (0 : ℝ) < 2 ^ b₀ := by positivity
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    nlinarith
  have hd : 2 / (2 : ℝ) ^ P.last ≤ 2 / (2 : ℝ) ^ b₀ :=
    gaussian_round_budget_mono b₀ P.last (by omega)
  have hneg (j : Fin (2 ^ k)) :
      ‖gaussianScalarDecode P.last (gaussianDyadicFFT P.last k (gaussianDirectTwiddles P.last k)
        (fun i => samples[i.val])).values[j.val] - (radixTwoFourier k f).1 j‖ ≤ 1 / (2 : ℝ) ^ v := by
    have h := gaussian_dyadic_fft_error P.last k (gaussianDirectTwiddles P.last k)
      (fun i => samples[i.val]) f M (2 / (2 : ℝ) ^ b₀)
      (by dsimp [P, gaussianOptimizedPrecisions]; omega) (by positivity) (by positivity)
      hf he (fun l i => (gaussian_direct_twiddles_error P.last k l i).1) j
    apply h.trans
    calc
      _ ≤ (3 : ℝ) ^ k * (2 / (2 : ℝ) ^ b₀ + (k : ℝ) * ((M : ℝ) + 1) * (2 / (2 : ℝ) ^ b₀)) := by
        gcongr
      _ ≤ _ := gaussian_fft_precision_budget k M v
  intro j
  change ‖gaussianScalarDecode (P.last + k)
    (gaussianDyadicFFT P.last k (gaussianDirectTwiddles P.last k)
      (fun i => samples[i.val])).values[j.val] - (radixTwoNormalisedFourier k f).1 j‖ ≤ _
  simpa only [pow_add, div_div] using
    gaussian_dyadic_normalised_fft_transport P.last k (gaussianDirectTwiddles P.last k)
      (fun i => samples[i.val]) f (1 / (2 : ℝ) ^ v) hneg j

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

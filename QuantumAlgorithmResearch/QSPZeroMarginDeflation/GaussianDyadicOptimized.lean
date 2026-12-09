module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitExp
public import Qatlib.Concepts.LaurentPolys.CircleComplement
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Correctness of the separate real-part based finite four-FFT pipeline.
The old precision selector is not used to certify the new execution. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- G170: precision is linear in the grid exponent, floor and output targets. -/
theorem gaussian_optimized_precision_envelope (k s v : ℕ) :
    let P := gaussianOptimizedPrecisions k s v
    P.first ≤ 32 * (k + s + v + 16) ∧ P.log ≤ 32 * (k + s + v + 16) ∧
    P.half ≤ 32 * (k + s + v + 16) ∧ P.last ≤ 32 * (k + s + v + 16) := by
  have hk : (k + 1).size ≤ k + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hs : (s + 2).size ≤ s + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have htwo : (1 + 1 : ℕ).size = 2 := by decide
  dsimp only [gaussianOptimizedPrecisions, gaussianFFTPrecision]
  simp only [htwo, show s + 1 + 1 = s + 2 by omega]
  omega

/-- The integer first-three-stage program equals the existing benchmark
program at the new, arbitrary local target. This does not assert equality
with the old full pipeline, whose precision and exponential are different. -/
theorem gaussian_optimized_half_eq (d k s v : ℕ) (t1 t2 t3 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) :
    generalFloorOptimizedHalfRun d k s v t1 t2 t3 x =
      generalFloorIntegerHalfRun d k s
        ((gaussianOptimizedPrecisions k s v).last + 2 * (s + 1) + 3) t1 t2 t3 x := by
  dsimp only [generalFloorOptimizedHalfRun, gaussianOptimizedPrecisions,
    generalFloorIntegerHalfRun, generalFloorIntegerLogFFT,
    generalFloorIntegerLogSamples, generalFloorIntegerSamples]
  simp only [gaussian_shared_positive_fft_eq, gaussian_shared_fft_eq,
    Vector.getElem_map, gaussian_integer_dyadic_log_eq]

theorem gaussian_optimized_reencode_error (d b : ℕ) (input : GaussianDyadicInput d) :
    ∀ i, ‖gaussianScalarDecode b (gaussianShortShiftReencode input b i) -
      gaussianDyadicDecode input i‖ ≤ 2 / (2 : ℝ) ^ b := by
  rw [gaussian_short_shift_reencode_eq, gaussian_shift_reencode_eq]
  exact gaussian_reencode_error d b input

/-- G171: no low-precision third-FFT accuracy certificate is left to the caller. -/
theorem gaussian_optimized_half_error (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
      (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
      (gaussianShortShiftReencode input P.first)
    ∀ j : Fin (2 ^ k),
      ‖gaussianScalarDecode P.half third.values[j.val] -
        (sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 j‖ ≤
        1 / (2 : ℝ) ^ (P.last + 2 * (s + 1) + 3) := by
  dsimp only
  rw [gaussian_optimized_half_eq]
  exact general_floor_integer_half_error d k s _ _ _ _ _ (gaussianDyadicDecode input) hfit hP
    (gaussian_optimized_reencode_error d _ input)
    (fun l j => (gaussian_direct_twiddles_error _ k l j).1)
    (fun l j => (gaussian_direct_twiddles_error _ k l j).1)
    (fun l j => (gaussian_direct_twiddles_error _ k l j).1)

/-- G172: both signs of the real-part bound hold for this actual new run. -/
theorem gaussian_optimized_half_real_bound (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
      (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
      (gaussianShortShiftReencode input P.first)
    ∀ j : Fin (2 ^ k), |(gaussianScalarDecode P.half third.values[j.val]).re| ≤ (s : ℝ) + 2 := by
  dsimp only
  intro j
  have he := gaussian_optimized_half_error d k s v input hfit hP j
  have h := gaussian_real_abs_transfer _ _ ((s : ℝ) + 1) _
    (gaussian_floor_half_real_bound d k s (gaussianDyadicDecode input) hP j) he
  have hE : 1 / (2 : ℝ) ^ ((gaussianOptimizedPrecisions k s v).last + 2 * (s + 1) + 3) ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  linarith

/-- G173: the actual new finite exp samples approximate the original half spectrum. -/
theorem gaussian_optimized_exp_error (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let samples := generalFloorOptimizedExpSamples d k s v (gaussianDirectTwiddles P.first k)
      (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
      (gaussianShortShiftReencode input P.first)
    ∀ j : Fin (2 ^ k),
      ‖gaussianScalarDecode P.last samples[j.val] -
        Complex.exp ((sampleHalfProjectionRun k (generalFloorLogReference k s
          (gaussianDyadicDecode input))).1 j)‖ ≤ 3 / (2 : ℝ) ^ P.last := by
  dsimp only [generalFloorOptimizedExpSamples]
  simp only [Vector.getElem_map]
  intro j
  exact gaussian_split_exp_of_half_approx d k s _ _ (gaussianDyadicDecode input) hP j _
    (gaussian_optimized_half_error d k s v input hfit hP j)

/-- The extra last-stage guard bit pays for three local ulps, while the
FFT magnitude bound uses only the real part of the original half spectrum. -/
theorem gaussian_optimized_fourier_error (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let run := generalFloorOptimizedFourierRun d k s v (gaussianDirectTwiddles P.first k)
      (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
      (gaussianDirectTwiddles P.last k) (gaussianShortShiftReencode input P.first)
    ∀ j : Fin (2 ^ k),
      ‖gaussianScalarDecode (P.last + k) run.values[j.val] -
        (radixTwoNormalisedFourier k (fun l => Complex.exp
          ((sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 l))).1 j‖ ≤
        1 / (2 : ℝ) ^ (v + k) := by
  let P := gaussianOptimizedPrecisions k s v
  let M := 2 ^ (2 * (s + 1))
  let b₀ := gaussianFFTPrecision k M v
  let samples := generalFloorOptimizedExpSamples d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode input P.first)
  let f : Fin (2 ^ k) → ℂ := fun l => Complex.exp
    ((sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 l)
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
          gaussian_floor_half_real_bound d k s (gaussianDyadicDecode input) hP j))
      _ ≤ _ := by simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using gaussian_exp_nat_real_bound (s + 1)
  have he (j : Fin (2 ^ k)) : ‖gaussianScalarDecode P.last samples[j.val] - f j‖ ≤ 2 / (2 : ℝ) ^ b₀ := by
    have h := gaussian_optimized_exp_error d k s v input hfit hP j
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
  dsimp only [generalFloorOptimizedFourierRun]
  rw [gaussian_shared_fft_eq]
  intro j
  simpa only [pow_add, div_div] using
    gaussian_dyadic_normalised_fft_transport P.last k (gaussianDirectTwiddles P.last k)
      (fun i => samples[i.val]) f (1 / (2 : ℝ) ^ v) hneg j

/-- G174: truncated actual coefficients have the original analytic l1 budget. -/
theorem gaussian_optimized_output_error (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let a := generalFloorOptimizedOutput d k s v (gaussianDirectTwiddles P.first k)
      (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
      (gaussianDirectTwiddles P.last k) (gaussianShortShiftReencode input P.first)
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
    (∑ i : Fin (d + 1), ‖(generalFloorOutput (gaussianDyadicDecode input)
      (1 / (2 : ℝ) ^ s) k).coeff i.val - gaussianDyadicDecode a i‖) ≤
        (d + 1 : ℕ) / (2 : ℝ) ^ (v + k) := by
  dsimp only
  let P := gaussianOptimizedPrecisions k s v
  let a := generalFloorOptimizedOutput d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianDirectTwiddles P.last k) (gaussianShortShiftReencode input P.first)
  let Q := generalFloorOutput (gaussianDyadicDecode input) (1 / (2 : ℝ) ^ s) k
  have he (i : Fin (d + 1)) : ‖Q.coeff i.val - gaussianDyadicDecode a i‖ ≤ 1 / (2 : ℝ) ^ (v + k) := by
    have h := gaussian_optimized_fourier_error d k s v input hfit hP (Fin.ofNat (2 ^ k) i.val)
    rw [general_floor_unscaled_coefficients d k s (gaussianDyadicDecode input) hfit hP] at h
    rw [show Q.coeff i.val = (generalFloorRun (gaussianDyadicDecode input) (1 / (2 : ℝ) ^ s) k).coefficients
      (Fin.ofNat (2 ^ k) i.val) from general_floor_output_coeff d k _ _ i, norm_sub_rev]
    exact h
  refine ⟨laurentCoefficientPolynomial_degree _, ?_⟩
  calc
    _ ≤ ∑ _i : Fin (d + 1), 1 / (2 : ℝ) ^ (v + k) := Finset.sum_le_sum (fun i _ => he i)
    _ = _ := by simp [div_eq_mul_inv]

/-- G175: generated finite data satisfy the original whole-circle and same
Bool Gram guarantee. This is correctness, not a total bit-time claim. -/
theorem general_floor_optimized_finite_residual (d t : ℕ) (input : GaussianDyadicInput d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let a := generalFloorOptimizedFiniteOutput d t input
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
        circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
      (a.imagNumerator i).natAbs.size ≤ a.precision + 2) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let a := generalFloorOptimizedFiniteOutput d t input
  have hgrid := gaussian_sqrt_grid_sufficient d s hd (by dsimp [s]; omega)
  have hfit : d + 1 ≤ 2 ^ k := by
    have hh := hgrid.2.1
    change 2 * d < 2 ^ k at hh
    omega
  have hQ := hgrid.2.2.2 (gaussianDyadicDecode input) hP
  have hout := gaussian_optimized_output_error d k s v input hfit hP
  change (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧ _ at hout
  have hpow : (32 : ℝ) ≤ 2 ^ s := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 5 ≤ s by dsimp [s]; omega)
  have hε : 16 / (2 : ℝ) ^ s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have herr := general_output_rounding_residual d (generalFloorInput (gaussianDyadicDecode input))
    (generalFloorOutput (gaussianDyadicDecode input) (1 / (2 : ℝ) ^ s) k) (gaussianDyadicDecode a)
    (16 / (2 : ℝ) ^ s) (by positivity) hε hQ.1
    (by intro z hz; simpa only [show (16 / (2 : ℝ) ^ s) / 2 = 8 / (2 : ℝ) ^ s by ring] using hQ.2 z hz)
    (hout.2.trans (gaussian_integer_output_budget d k s))
  have hbudget : 16 / (2 : ℝ) ^ s ≤ 1 / (2 : ℝ) ^ t := by
    calc
      _ = (1 / 2 : ℝ) / (2 : ℝ) ^ t := by dsimp only [s]; rw [pow_add]; norm_num; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine ⟨hout.1, fun z hz => ⟨((herr z hz).1).trans hbudget, ((herr z hz).2).trans hbudget⟩, ?_⟩
  intro i
  exact (gaussian_output_numerators_of_residual d a (generalFloorInput (gaussianDyadicDecode input))
    (fun z hz => ((herr z hz).1).trans hε.le) i).2.2

/-- G176: even a large imaginary component has only a parameter-linear
numerator bit length at the new working precision. -/
theorem gaussian_optimized_half_bits (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
      (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
      (gaussianShortShiftReencode input P.first)
    ∀ j : Fin (2 ^ k), GaussianScalarBits third.values[j.val] (P.half + k + (s + 2).size + 2) := by
  dsimp only
  let P := gaussianOptimizedPrecisions k s v
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode input P.first)
  intro j
  let w := gaussianScalarDecode P.half third.values[j.val]
  let z := (sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 j
  have he : ‖w - z‖ ≤ 1 :=
    (gaussian_optimized_half_error d k s v input hfit hP j).trans
      ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hz := gaussian_floor_half_reference_bound d k s (gaussianDyadicDecode input) hP j
  have hN : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hn : ‖w‖ ≤ ((2 ^ k * (s + 2) : ℕ) : ℝ) := by
    calc
      _ ≤ ‖w - z‖ + ‖z‖ := norm_le_norm_sub_add w z
      _ ≤ 1 + ((2 ^ k * (s + 1) : ℕ) : ℝ) := add_le_add he hz
      _ ≤ _ := by push_cast; nlinarith
  have hraw := gaussian_scalar_numerator_bound P.half (2 ^ k * (s + 2)) third.values[j.val] hn
  have hbound : 2 ^ P.half * (2 ^ k * (s + 2)) < 2 ^ (P.half + k + (s + 2).size) := by
    calc
      _ = (2 ^ P.half * 2 ^ k) * (s + 2) := by ring
      _ < (2 ^ P.half * 2 ^ k) * 2 ^ (s + 2).size :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self (s + 2)) (by positivity)
      _ = _ := by rw [pow_add, pow_add]
  have hb1 := Nat.size_le.mpr (hraw.1.trans_lt hbound)
  have hb2 := Nat.size_le.mpr (hraw.2.trans_lt hbound)
  change GaussianScalarBits third.values[j.val] (P.half + k + (s + 2).size + 2)
  exact ⟨hb1.trans (by omega), hb2.trans (by omega)⟩

/-- Counter instrumentation preserves every finite output integer. -/
theorem gaussian_optimized_counted_output_eq (d k s v : ℕ) (input : GaussianDyadicInput d) :
    (generalFloorOptimizedCountedRun d k s v input).output =
      generalFloorOptimizedOutput d k s v
        (gaussianDirectTwiddles (gaussianOptimizedPrecisions k s v).first k)
        (gaussianDirectTwiddles (gaussianOptimizedPrecisions k s v).log k)
        (gaussianDirectTwiddles (gaussianOptimizedPrecisions k s v).half k)
        (gaussianDirectTwiddles (gaussianOptimizedPrecisions k s v).last k)
        (gaussianShortShiftReencode input (gaussianOptimizedPrecisions k s v).first) := by
  have hvals (z : GaussianDyadicScalar) :=
    (gaussian_counted_split_exp_correct (gaussianOptimizedPrecisions k s v).half (s + 2)
      (gaussianOptimizedPrecisions k s v).last z).1
  dsimp only [generalFloorOptimizedCountedRun, generalFloorOptimizedOutput,
    generalFloorOptimizedFourierRun, generalFloorOptimizedExpSamples]
  simp only [Vector.getElem_map, hvals]

/-- G177: the actual three finite series lengths of the new exp stage have
an N times parameter-linear bound, with the same output as G175's producer. -/
theorem gaussian_optimized_counted_terms (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let run := generalFloorOptimizedCountedRun d k s v input
    run.output = generalFloorOptimizedOutput d k s v (gaussianDirectTwiddles P.first k)
      (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
      (gaussianDirectTwiddles P.last k) (gaussianShortShiftReencode input P.first) ∧
    run.splitTerms = (∑ j : Fin (2 ^ k),
      (run.splitRuns[j.val].realTerms + run.splitRuns[j.val].phaseTerms + run.splitRuns[j.val].piTerms)) ∧
    run.splitTerms ≤ 512 * (2 ^ k) * (k + s + v + 16) := by
  dsimp only
  refine ⟨gaussian_optimized_counted_output_eq d k s v input, rfl, ?_⟩
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode input P.first)
  let runs := third.values.map (fun z => gaussianCountedSplitExp P.half z (s + 2) P.last)
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at henv
  have hsize : (s + 2).size ≤ s + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hpoint (j : Fin (2 ^ k)) :
      runs[j.val].realTerms + runs[j.val].phaseTerms + runs[j.val].piTerms ≤ 512 * A := by
    have hbits := (gaussian_optimized_half_bits d k s v input hfit hP j).2
    change third.values[j.val].2.natAbs.size ≤ P.half + k + (s + 2).size + 2 at hbits
    have h := gaussian_split_exp_terms_bound P.half (s + 2) P.last third.values[j.val]
    change (gaussianCountedSplitExp P.half third.values[j.val] (s + 2) P.last).realTerms +
      (gaussianCountedSplitExp P.half third.values[j.val] (s + 2) P.last).phaseTerms +
      (gaussianCountedSplitExp P.half third.values[j.val] (s + 2) P.last).piTerms ≤ _ at h
    have hsum : 4 * P.last + 20 * (s + 2) + 2 * third.values[j.val].2.natAbs.size + 128 ≤ 512 * A := by
      dsimp only [A] at henv ⊢
      omega
    simpa only [runs, Vector.getElem_map] using h.trans hsum
  change (∑ j : Fin (2 ^ k),
    (runs[j.val].realTerms + runs[j.val].phaseTerms + runs[j.val].piTerms)) ≤ 512 * (2 ^ k) * A
  calc
    _ ≤ ∑ _j : Fin (2 ^ k), 512 * A := Finset.sum_le_sum (fun j _ => hpoint j)
    _ = _ := by simp [mul_comm, mul_left_comm]

private theorem optimized_exp_work (a : ℕ) (x : GaussianDyadicScalar) (B b W : ℕ)
    (hW : gaussianIntegerExpBits a x B b ≤ W) : GaussianExpWorkBounded a x B b W := by
  have h := gaussian_integer_exp_work_bits a x B b
  exact ⟨fun i hi z hz => (h.1 i hi z hz).trans hW,
    fun i hi z hz => (h.2.1 i hi z hz).trans hW,
    fun z hz => (h.2.2 z hz).trans hW⟩

/-- G178: the specified split-exp integer data have a common cubic budget
in the new public parameters. This does not audit a machine's peak storage. -/
theorem gaussian_optimized_split_work (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    GaussianOptimizedSplitWorkBounded d k s v input (8192 * (128 * (k + s + v + 16)) ^ 3) := by
  dsimp only [GaussianOptimizedSplitWorkBounded]
  intro j
  let P := gaussianOptimizedPrecisions k s v
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode input P.first)
  let x := third.values[j.val]
  let p := gaussianSplitPrecision (s + 2) P.last
  let K := p + x.2.natAbs.size + 2
  let A := k + s + v + 16
  let S := 128 * A
  let W := 8192 * S ^ 3
  change GaussianExpWorkBounded P.half (x.1, 0) (s + 2) p W ∧
    GaussianExpWorkBounded (p + 3) (0, gaussianReducedAngle P.half x.2 p) 8 (p + 3) W ∧
    (∀ i : ℕ, i < K + 3 → ∀ z ∈ gaussianAtanIntegerWork 5 i, z.natAbs.size ≤ W) ∧
    (∀ i : ℕ, i < K + 3 → ∀ z ∈ gaussianAtanIntegerWork 239 i, z.natAbs.size ≤ W) ∧
    (∀ z ∈ gaussianPiWork K, z.natAbs.size ≤ W) ∧
    (∀ z ∈ gaussianPhaseReductionWork P.half K x.2, z.natAbs.size ≤ W) ∧
    (∀ z ∈ gaussianSplitProductWork P.half x (s + 2) P.last, z.natAbs.size ≤ W)
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at henv
  have hsize : (s + 2).size ≤ s + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hy := (gaussian_optimized_half_bits d k s v input hfit hP j).2
  change x.2.natAbs.size ≤ P.half + k + (s + 2).size + 2 at hy
  have hyA : x.2.natAbs.size ≤ 33 * A := by dsimp only [A] at henv ⊢; omega
  have hp : p ≤ 35 * A := by dsimp only [p, gaussianSplitPrecision, A] at ⊢ henv; omega
  have hS : 1 ≤ S := by dsimp [S, A]; omega
  have hS1 : S ≤ S ^ 2 := by simpa only [pow_one] using pow_le_pow_right₀ hS (by omega : 1 ≤ 2)
  have hS2 : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS (by omega)
  have hsmall : P.half + x.2.natAbs.size + 8 ≤ S := by dsimp only [S, A] at ⊢ henv hyA; omega
  have hK : K + 8 ≤ S := by dsimp only [K, S, A] at ⊢ hp hyA; omega
  have hreal : P.half + P.last + (s + 2) + 16 ≤ S := by dsimp only [S, A] at ⊢ henv; omega
  have hphase : p + 80 ≤ S := by dsimp only [S, A] at ⊢ hp; omega
  have hsq : 16 * S ^ 2 ≤ W := by
    dsimp only [W]
    exact (Nat.mul_le_mul_left 16 hS2).trans (Nat.mul_le_mul_right _ (by norm_num))
  have hx := gaussian_optimized_half_real_bound d k s v input hfit hP j
  change |(gaussianScalarDecode P.half x).re| ≤ (s : ℝ) + 2 at hx
  have hxB : |(gaussianScalarDecode P.half x).re| ≤ ((s + 2 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hx
  have hr : gaussianIntegerExpBits P.half (x.1, 0) (s + 2) p ≤ W := by
    apply (gaussian_split_real_exp_work_bound P.half (s + 2) P.last x hxB).trans
    dsimp only [W]
    exact Nat.mul_le_mul_left 8192 (pow_le_pow_left₀ (by positivity) hreal 3)
  have hph : gaussianIntegerExpBits (p + 3) (0, gaussianReducedAngle P.half x.2 p) 8 (p + 3) ≤ W := by
    apply (gaussian_reduced_phase_exp_work_bound P.half p x.2).trans
    calc
      _ ≤ 512 * S ^ 2 := Nat.mul_le_mul_left 512 (pow_le_pow_left₀ (by positivity) hphase 2)
      _ ≤ W := by dsimp only [W]; exact (Nat.mul_le_mul_left 512 hS2).trans (Nat.mul_le_mul_right _ (by norm_num))
  have hpi : gaussianPiBits K ≤ W :=
    (gaussian_integer_pi_bits K).2.2.2.trans
      ((Nat.mul_le_mul_left 16 (pow_le_pow_left₀ (by positivity) hK 2)).trans hsq)
  refine ⟨optimized_exp_work _ _ _ _ _ hr, optimized_exp_work _ _ _ _ _ hph, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi z hz
    have h := (gaussian_atan_integer_work_bits 5 (K + 3)).2 i hi z hz
    exact h.trans ((by dsimp [gaussianPiBits]; omega : gaussianAtanBits 5 (K + 3) ≤ gaussianPiBits K).trans hpi)
  · intro i hi z hz
    have h := (gaussian_atan_integer_work_bits 239 (K + 3)).2 i hi z hz
    exact h.trans ((by dsimp [gaussianPiBits]; omega : gaussianAtanBits 239 (K + 3) ≤ gaussianPiBits K).trans hpi)
  · intro z hz
    exact ((gaussian_integer_pi_bits K).2.2.1 z hz).trans hpi
  · intro z hz
    apply (gaussian_phase_reduction_work_bits P.half K x.2 z hz).trans
    have hred : P.half + x.2.natAbs.size + 16 * (K + 8) ^ 2 + 8 ≤ S + 16 * S ^ 2 := by
      have hh := Nat.mul_le_mul_left 16 (pow_le_pow_left₀ (by positivity) hK 2)
      omega
    apply hred.trans
    calc
      _ ≤ 17 * S ^ 2 := by omega
      _ ≤ W := by dsimp only [W]; exact (Nat.mul_le_mul_left 17 hS2).trans (Nat.mul_le_mul_right _ (by norm_num))
  · intro z hz
    apply (gaussian_split_product_work_bits P.half (s + 2) P.last x hxB z hz).trans
    have hprod : 4 * p + 2 * (s + 2) + 8 ≤ 2 * S := by dsimp only [S, A] at ⊢ hp; omega
    apply hprod.trans
    calc
      _ ≤ 2 * S ^ 2 := Nat.mul_le_mul_left 2 hS1
      _ ≤ W := by dsimp only [W]; exact (Nat.mul_le_mul_left 2 hS2).trans (Nat.mul_le_mul_right _ (by norm_num))

/-- G179: a strict comparison of actual finite-series schedules, including
the new phase and pi loops. It is not a comparison of total bit-machine costs. -/
theorem gaussian_optimized_terms_strict_improvement (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1)
    (hgap : 128 * (k + s + v + 16) < 2 ^ k * (s + 1)) :
    (generalFloorOptimizedCountedRun d k s v input).splitTerms <
      (generalFloorShortJoinedRun d k s v input).kernel.expTerms := by
  have hnew := (gaussian_optimized_counted_terms d k s v input hfit hP).2.2
  have hmul := Nat.mul_lt_mul_of_pos_left hgap (by positivity : 0 < 4 * (2 : ℕ) ^ k)
  have hmiddle : 512 * (2 ^ k) * (k + s + v + 16) < 4 * (2 ^ k) ^ 2 * (s + 1) := by
    nlinarith only [hmul]
  have hold : 4 * (2 ^ k) ^ 2 * (s + 1) <
      (generalFloorShortJoinedRun d k s v input).kernel.expTerms := by
    dsimp only [generalFloorShortJoinedRun]
    exact gaussian_current_exp_work_lower d k s v _ _ _ _ _
  exact hnew.trans_lt (hmiddle.trans hold)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

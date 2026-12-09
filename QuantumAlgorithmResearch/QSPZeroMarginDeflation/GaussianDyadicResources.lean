module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicResourceModel
public import Qatlib.Concepts.LaurentPolys.CircleComplement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Generator-independent numerical resources, instantiated by the new
integer direct tables and aggregated from a single counted execution.
Old frozen interfaces remain in GaussianDyadicAccuracy unchanged. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private theorem gaussian_size_le_value (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem gaussian_scalar_bound_mono (x : GaussianDyadicScalar) {L U : ℕ}
    (h : GaussianScalarBound x L) (hLU : L ≤ U) : GaussianScalarBound x U :=
  ⟨h.1.trans hLU, h.2.trans hLU⟩

private theorem gaussian_nat_mul_bits (x y a b : ℕ) (hx : x.size ≤ a) (hy : y.size ≤ b) :
    (x * y).size ≤ a + b := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) a b
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [← Int.natCast_mul, Int.natAbs_natCast] using h

/-- Generator-independent version of the existing resource proof.
Only the family's local error and raw table magnitude are required. -/
theorem gaussian_family_first_fft_bits (T : GaussianTableFamily) (hT : GaussianTableFamilyAccurate T) (d k b : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let x := gaussianReencode input b
    let f : Fin (2 ^ k) → GaussianDyadicScalar := fun j => gaussianScalarConj
      (if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
    GaussianFFTIntegerBounded ((2 : ℤ) ^ b) k (T b k) f
      (2 ^ (2 * b + 2 * k + 3) - 1) := by
  dsimp only
  let f : Fin (2 ^ k) → GaussianDyadicScalar := fun j => gaussianScalarConj
    (if h : j.val < d + 1 then gaussianReencode input b ⟨j.val, h⟩ else (0, 0))
  have hx (j : Fin (2 ^ k)) : GaussianScalarBound (f j) (2 ^ b) := by
    apply gaussian_scalar_bound_conj
    split_ifs with hj
    · exact gaussian_reencode_numerator_bound d b input hP ⟨j.val, hj⟩
    · simp [GaussianScalarBound]
  have ht (l : Fin k) (j : Fin (2 ^ l.val)) :
      GaussianScalarBound (T b k l j) (2 ^ b) := by
    exact (hT b k l j).2
  have h := gaussian_shared_fft_integer_bits b k (2 ^ b) (T b k) f
    (one_le_pow₀ (by norm_num)) hx ht
  simpa only [Nat.size_pow, show b + 2 * k + (b + 1) + 2 = 2 * b + 2 * k + 3 by omega] using h

/-- Generator-independent version of the existing resource proof.
Only the family's local error and raw table magnitude are required. -/
theorem gaussian_family_first_values_bound (T : GaussianTableFamily) (hT : GaussianTableFamilyAccurate T) (d k b : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let x := gaussianReencode input b
    let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ b) k (T b k)
      (fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
    ∀ j : Fin (2 ^ k), GaussianScalarBound first.values[j.val] (2 ^ (b + 2 * k)) := by
  dsimp only
  let f : Fin (2 ^ k) → GaussianDyadicScalar :=
    fun j => if h : j.val < d + 1 then gaussianReencode input b ⟨j.val, h⟩ else (0, 0)
  have hx (j : Fin (2 ^ k)) : GaussianScalarBound (gaussianScalarConj (f j)) (2 ^ b) := by
    apply gaussian_scalar_bound_conj
    dsimp only [f]
    split_ifs with hj
    · exact gaussian_reencode_numerator_bound d b input hP ⟨j.val, hj⟩
    · simp [GaussianScalarBound]
  have ht (l : Fin k) (j : Fin (2 ^ l.val)) : GaussianScalarBound (T b k l j) (2 ^ b) := by
    exact (hT b k l j).2
  have h := (gaussian_shared_fft_integer_bounds b k (2 ^ b) (T b k)
    (fun j => gaussianScalarConj (f j)) (one_le_pow₀ (by norm_num)) hx ht).1
  have hscale : 3 ^ k * 2 ^ b ≤ 2 ^ (b + 2 * k) := by
    calc
      _ ≤ ((2 : ℕ) ^ 2) ^ k * 2 ^ b := by gcongr; norm_num
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  intro j
  change GaussianScalarBound (gaussianSharedPositiveFFT ((2 : ℤ) ^ b) k (T b k) f).values[j.val] _
  simp only [gaussianSharedPositiveFFT, Vector.getElem_map]
  exact gaussian_scalar_bound_conj _ _ (gaussian_scalar_bound_mono _ (h j) hscale)

/-- Generator-independent version of the existing resource proof.
Only the family's local error and raw table magnitude are required. -/
theorem gaussian_family_defect_bits (T : GaussianTableFamily) (hT : GaussianTableFamilyAccurate T) (d k s b : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let x := gaussianReencode input b
    let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ b) k (T b k)
      (fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
    ∀ j : Fin (2 ^ k), ∀ n ∈ gaussianDefectWork b s first.values[j.val],
      n.natAbs.size ≤ 2 * b + s + 4 * k + 3 := by
  dsimp only
  intro j
  exact gaussian_defect_integer_bits b k s _ (gaussian_family_first_values_bound T hT d k b input hP j)

/-- Generator-independent version of the existing resource proof.
Only the family's local error and raw table magnitude are required. -/
theorem gaussian_family_four_fft_bits (T : GaussianTableFamily) (hT : GaussianTableFamilyAccurate T) (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianCompactPrecisions k s v
    GaussianFourFFTIntegerBounded d k s v (T P.first k)
      (T P.log k) (T P.half k)
      (T P.last k) (gaussianReencode input P.first)
      (2 ^ gaussianSharedWorkBits k s v - 1) := by
  dsimp only
  let P := gaussianCompactPrecisions k s v
  let H := 2 ^ k * (s + 1)
  let r := gaussianFFTPrecision k (s + 1) (P.last + 2 * H + 4)
  let W := gaussianSharedWorkBits k s v
  let p := gaussianDyadicDecode input
  let x := gaussianReencode input P.first
  let t1 := T P.first k
  let t2 := T P.log k
  let t3 := T P.half k
  let t4 := T P.last k
  let f : Fin (2 ^ k) → GaussianDyadicScalar :=
    fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0)
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k t1 f
  let logs := first.values.map (fun z => gaussianDyadicLog (2 * P.first + s)
    (gaussianIntegerDefect P.first s z).toNat P.log)
  let second := gaussianSharedFFT ((2 : ℤ) ^ P.log) k t2 (fun j => logs[j.val])
  let bins := gaussianHalfBins k second.values
  let third := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.half) k t3 (fun j => bins[j.val])
  let samples := third.values.map (fun z => gaussianDyadicExp P.half z (H + 1) P.last)
  have ht (b : ℕ) (l : Fin k) (j : Fin (2 ^ l.val)) :
      GaussianScalarBound (T b k l j) (2 ^ b) := by
    exact (hT b k l j).2
  have hte (b : ℕ) (l : Fin k) (j : Fin (2 ^ l.val)) :
      ‖gaussianScalarDecode b (T b k l j) - gaussianExactTwiddle l.val j‖ ≤
        2 / (2 : ℝ) ^ b := by
    exact (hT b k l j).1
  have hx := gaussian_reencode_error d P.first input
  have hlogs : logs = generalFloorIntegerLogSamples d k s P.log t1 x := by
    dsimp only [logs, first]
    rw [gaussian_shared_positive_fft_eq]
    rfl
  have hsecond : second = generalFloorIntegerLogFFT d k s r t1 t2 x := by
    dsimp only [second]
    rw [gaussian_shared_fft_eq, hlogs]
    rfl
  have hsamples : samples = generalFloorIntegerExpSamples d k s P.last t1 t2 t3 x := by
    dsimp only [samples, third, bins, second, logs, first]
    simp only [gaussian_shared_positive_fft_eq, gaussian_shared_fft_eq]
    rfl
  have hlognorm (j : Fin (2 ^ k)) : ‖gaussianScalarDecode P.log logs[j.val]‖ ≤ (s : ℝ) + 3 := by
    have he := (general_floor_integer_log_samples_error d k s P.log t1 x p hfit hP hx (hte P.first) j).2
    rw [← hlogs] at he
    have href := gaussian_floor_log_reference_bound d k s p hP j
    have herr : 2 / (2 : ℝ) ^ P.log ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have hh := norm_le_norm_sub_add (gaussianScalarDecode P.log logs[j.val]) (generalFloorLogReference k s p j)
    push_cast at href
    linarith
  have hcoeffnorm (j : Fin (2 ^ k)) :
      ‖gaussianScalarDecode (P.log + k) second.values[j.val]‖ ≤ (s : ℝ) + 2 := by
    have he := general_floor_integer_log_fft_error d k s r t1 t2 x p hfit hP hx (hte P.first) (hte P.log) j
    rw [← hsecond] at he
    change ‖gaussianScalarDecode (P.log + k) second.values[j.val] -
      (radixTwoNormalisedFourier k (generalFloorLogReference k s p)).1 j‖ ≤ 1 / (2 : ℝ) ^ (r + k) at he
    have href := gaussian_normalised_fft_norm k (generalFloorLogReference k s p) (s + 1 : ℕ)
      (gaussian_floor_log_reference_bound d k s p hP) j
    have herr : 1 / (2 : ℝ) ^ (r + k) ≤ 1 :=
      (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    have hh := norm_le_norm_sub_add (gaussianScalarDecode (P.log + k) second.values[j.val])
      ((radixTwoNormalisedFourier k (generalFloorLogReference k s p)).1 j)
    push_cast at href
    linarith
  have hbinsnorm (j : Fin (2 ^ k)) : ‖gaussianScalarDecode P.half bins[j.val]‖ ≤ (s : ℝ) + 2 := by
    change ‖gaussianScalarDecode ((P.log + k) + 1) (gaussianHalfBins k second.values)[j.val]‖ ≤ _
    rw [gaussian_half_bins_exact]
    exact gaussian_half_reference_norm k _ ((s : ℝ) + 2) (by positivity) hcoeffnorm j
  have hexpnorm (j : Fin (2 ^ k)) :
      ‖gaussianScalarDecode P.last samples[j.val]‖ ≤ (2 : ℝ) ^ (2 * H + 2) := by
    have he := general_floor_integer_exp_samples_error d k s P.last t1 t2 t3 x p hfit hP
      hx (hte P.first) (hte P.log) (hte P.half) j
    rw [← hsamples] at he
    have href := gaussian_exp_norm_nat_bound H _ (gaussian_floor_half_reference_bound d k s p hP j)
    have herr : 2 / (2 : ℝ) ^ P.last ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have hh := norm_le_norm_sub_add (gaussianScalarDecode P.last samples[j.val])
      (Complex.exp ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j))
    have hp : (1 : ℝ) ≤ 2 ^ (2 * H) := one_le_pow₀ (by norm_num)
    push_cast at href
    rw [pow_add]
    norm_num only [pow_two]
    nlinarith
  have hsmall : (s : ℝ) + 3 ≤ (2 : ℝ) ^ (s + 3).size := by
    exact_mod_cast (Nat.lt_size_self (s + 3)).le
  have hW1 : 2 * P.first + 2 * k + 3 ≤ W := by
    change 2 * P.first + 2 * k + 3 ≤
      2 * (P.first + P.log + P.half + P.last) + 2 * k + (s + 3).size + 2 * H + 5
    omega
  have hW2 : 2 * P.log + (s + 3).size + 2 * k + 3 ≤ W := by
    change 2 * P.log + (s + 3).size + 2 * k + 3 ≤
      2 * (P.first + P.log + P.half + P.last) + 2 * k + (s + 3).size + 2 * H + 5
    omega
  have hW3 : 2 * P.half + (s + 3).size + 2 * k + 3 ≤ W := by
    change 2 * P.half + (s + 3).size + 2 * k + 3 ≤
      2 * (P.first + P.log + P.half + P.last) + 2 * k + (s + 3).size + 2 * H + 5
    omega
  have hW4 : 2 * P.last + (2 * H + 2) + 2 * k + 3 ≤ W := by
    change 2 * P.last + (2 * H + 2) + 2 * k + 3 ≤
      2 * (P.first + P.log + P.half + P.last) + 2 * k + (s + 3).size + 2 * H + 5
    omega
  change GaussianFFTIntegerBounded ((2 : ℤ) ^ P.first) k t1 (fun j => gaussianScalarConj (f j)) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.log) k t2 (fun j => logs[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.half) k t3 (fun j => gaussianScalarConj bins[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.last) k t4 (fun j => samples[j.val]) (2 ^ W - 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply gaussian_fft_integer_bound_mono _ k t1 (fun j => gaussianScalarConj (f j)) _ _ ?_
      (gaussian_family_first_fft_bits T hT d k P.first input hP)
    exact Nat.sub_le_sub_right (pow_le_pow_right₀ (by norm_num) hW1) 1
  · exact gaussian_fft_bits_from_norm P.log k (s + 3).size W t2 (fun j => logs[j.val])
      (fun j => (hlognorm j).trans hsmall) (ht P.log) hW2
  · apply gaussian_fft_bits_from_norm P.half k (s + 3).size W t3 _ ?_ (ht P.half) hW3
    intro j
    rw [gaussian_scalar_decode_conj, norm_star]
    exact (hbinsnorm j).trans (by linarith)
  · exact gaussian_fft_bits_from_norm P.last k (2 * H + 2) W t4 _ hexpnorm (ht P.last) hW4

/-- Generator-independent version of the existing resource proof.
Only the family's local error and raw table magnitude are required. -/
theorem gaussian_family_log_stage_bounds (T : GaussianTableFamily) (hT : GaussianTableFamilyAccurate T) (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianCompactPrecisions k s v
    ∀ j : Fin (2 ^ k),
      let u := (gaussianFamilyLogInputs T d k s v input)[j.val]
      u.size ≤ gaussianLogStageInputBits k s v ∧
      gaussianLogTerms (2 * P.first + s) u (P.log + 2) ≤ gaussianLogStageTerms k s v ∧
      gaussianIntegerLogBits (2 * P.first + s) u P.log ≤ gaussianLogStageBits k s v := by
  dsimp only
  let P := gaussianCompactPrecisions k s v
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k (T P.first k)
    (fun j => if h : j.val < d + 1 then gaussianReencode input P.first ⟨j.val, h⟩ else (0, 0))
  intro j
  let w := gaussianIntegerDefect P.first s first.values[j.val]
  have hw : w.natAbs.size ≤ gaussianLogStageInputBits k s v :=
    gaussian_family_defect_bits T hT d k s P.first input hP j w (by
      change gaussianIntegerDefect P.first s first.values[j.val] ∈ gaussianDefectWork P.first s first.values[j.val]
      simp [gaussianDefectWork])
  have hnat : w.toNat ≤ w.natAbs := by
    have h := Int.toNat_add_toNat_neg_eq_natAbs w
    omega
  have hu : w.toNat.size ≤ gaussianLogStageInputBits k s v :=
    (Nat.size_le_size hnat).trans hw
  have hget : (gaussianFamilyLogInputs T d k s v input)[j.val] = w.toNat := by
    simp only [gaussianFamilyLogInputs, Vector.getElem_map]
    rfl
  rw [hget]
  refine ⟨hu, ?_, ?_⟩
  · simpa only [gaussianLogStageTerms, Nat.add_assoc] using
      gaussian_log_cutoff_le (2 * P.first + s) w.toNat P.log (gaussianLogStageInputBits k s v) hu
  · simpa only [gaussianLogStageBits, gaussianLogStageTerms, Nat.add_assoc] using
      gaussian_integer_log_budget_le (2 * P.first + s) w.toNat P.log (gaussianLogStageInputBits k s v) hu

/-- Generator-independent version of the existing resource proof.
Only the family's local error and raw table magnitude are required. -/
theorem gaussian_family_log_stage_work_bits (T : GaussianTableFamily) (hT : GaussianTableFamilyAccurate T) (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianCompactPrecisions k s v
    ∀ j : Fin (2 ^ k),
      let u := (gaussianFamilyLogInputs T d k s v input)[j.val]
      let n := gaussianLogTerms (2 * P.first + s) u (P.log + 2)
      let W := gaussianLogStageBits k s v
      (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork (2 ^ u.size - u) (2 ^ u.size) i, z.size ≤ W) ∧
      (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork 1 2 i, z.size ≤ W) ∧
      (∀ z ∈ gaussianIntegerLogWork (2 * P.first + s) u P.log, z.natAbs.size ≤ W) := by
  dsimp only
  let P := gaussianCompactPrecisions k s v
  intro j
  have hb := (gaussian_family_log_stage_bounds T hT d k s v input hP j).2.2
  obtain ⟨h1, h2, h3⟩ := gaussian_integer_log_work_bits (2 * P.first + s)
    (gaussianFamilyLogInputs T d k s v input)[j.val] P.log
  exact ⟨fun i hi z hz => (h1 i hi z hz).trans hb,
    fun i hi z hz => (h2 i hi z hz).trans hb, fun z hz => (h3 z hz).trans hb⟩

/-- Generator-independent version of the existing resource proof.
Only the family's local error and raw table magnitude are required. -/
theorem gaussian_family_log_stage_arithmetic (T : GaussianTableFamily) (hT : GaussianTableFamilyAccurate T) (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianCompactPrecisions k s v
    let r := generalFloorLogIntegerPipeline d k s v (T P.first k)
      (T P.log k) (T P.half k)
      (T P.last k) (gaussianReencode input P.first)
    r.logTerms ≤ 2 ^ k * gaussianLogStageTerms k s v ∧
    r.logArithmetic.multiplications ≤ 2 ^ k * (12 * gaussianLogStageTerms k s v + 5) ∧
    r.logArithmetic.additions ≤ 2 ^ k * (2 * gaussianLogStageTerms k s v + 2) ∧
    r.logArithmetic.divisions = 2 ^ k := by
  dsimp only
  let P := gaussianCompactPrecisions k s v
  let r := generalFloorLogIntegerPipeline d k s v (T P.first k)
    (T P.log k) (T P.half k)
    (T P.last k) (gaussianReencode input P.first)
  have hterms : r.logTerms = ∑ j : Fin (2 ^ k),
      gaussianLogTerms (2 * P.first + s) (gaussianFamilyLogInputs T d k s v input)[j.val] (P.log + 2) := by
    simp only [r, P, generalFloorLogIntegerPipeline, gaussianFamilyLogInputs, Vector.getElem_map, gaussianCountedIntegerLog]
  have hsum : r.logTerms ≤ 2 ^ k * gaussianLogStageTerms k s v := by
    rw [hterms]
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), gaussianLogStageTerms k s v :=
        Finset.sum_le_sum (fun j _ => (gaussian_family_log_stage_bounds T hT d k s v input hP j).2.1)
      _ = _ := by simp
  have hc := general_floor_integer_log_arithmetic d k s v (T P.first k)
    (T P.log k) (T P.half k)
    (T P.last k) (gaussianReencode input P.first)
  refine ⟨hsum, ?_, ?_, hc.2.2⟩
  · rw [hc.1]
    calc
      _ ≤ 12 * (2 ^ k * gaussianLogStageTerms k s v) + 5 * 2 ^ k := by gcongr
      _ = _ := by ring
  · rw [hc.2.1]
    calc
      _ ≤ 2 * (2 ^ k * gaussianLogStageTerms k s v) + 2 * 2 ^ k := by gcongr
      _ = _ := by ring

/-- Generator-independent version of the existing resource proof.
Only the family's local error and raw table magnitude are required. -/
theorem gaussian_family_exp_inputs_eq (T : GaussianTableFamily) (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let P := gaussianCompactPrecisions k s v
    gaussianFamilyExpInputs T d k s v input =
      (generalFloorIntegerHalfRun d k s (P.last + 2 * (2 ^ k * (s + 1)) + 4)
        (T P.first k) (T P.log k)
        (T P.half k) (gaussianReencode input P.first)).values := by
  simp only [gaussianFamilyExpInputs, gaussian_shared_positive_fft_eq, gaussian_shared_fft_eq,
    generalFloorIntegerHalfRun, generalFloorIntegerLogFFT, generalFloorIntegerLogSamples,
    generalFloorIntegerSamples, Vector.getElem_map, gaussian_counted_integer_log_value]
  rfl

/-- Generator-independent version of the existing resource proof.
Only the family's local error and raw table magnitude are required. -/
theorem gaussian_family_exp_stage_bounds (T : GaussianTableFamily) (hT : GaussianTableFamilyAccurate T) (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianCompactPrecisions k s v
    ∀ j : Fin (2 ^ k),
      let x := (gaussianFamilyExpInputs T d k s v input)[j.val]
      GaussianScalarBits x (gaussianExpStageInputBits k s v) ∧
      gaussianIntegerExpBits P.half x (2 ^ k * (s + 1) + 1) P.last ≤ gaussianExpStageBits k s v := by
  dsimp only
  let P := gaussianCompactPrecisions k s v
  let H := 2 ^ k * (s + 1)
  let u := P.last + 2 * H + 4
  let p := gaussianDyadicDecode input
  let x := gaussianReencode input P.first
  let t1 := T P.first k
  let t2 := T P.log k
  let t3 := T P.half k
  have hte (b : ℕ) (l : Fin k) (j : Fin (2 ^ l.val)) :
      ‖gaussianScalarDecode b (T b k l j) - gaussianExactTwiddle l.val j‖ ≤ 2 / (2 : ℝ) ^ b := by
    exact (hT b k l j).1
  intro j
  let z := (gaussianFamilyExpInputs T d k s v input)[j.val]
  have he := general_floor_integer_half_error d k s u t1 t2 t3 x p hfit hP
    (gaussian_reencode_error d P.first input) (hte P.first) (hte P.log) (hte P.half) j
  have hzEq : z = (generalFloorIntegerHalfRun d k s u t1 t2 t3 x).values[j.val] := by
    change (gaussianFamilyExpInputs T d k s v input)[j.val] = _
    rw [gaussian_family_exp_inputs_eq T]
  have href := gaussian_floor_half_reference_bound d k s p hP j
  have hE : 1 / (2 : ℝ) ^ u ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hz : ‖gaussianScalarDecode P.half z‖ ≤ ((H + 1 : ℕ) : ℝ) := by
    change ‖gaussianScalarDecode P.half (generalFloorIntegerHalfRun d k s u t1 t2 t3 x).values[j.val] -
      (sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j‖ ≤ 1 / (2 : ℝ) ^ u at he
    rw [← hzEq] at he
    have hn := norm_le_norm_sub_add (gaussianScalarDecode P.half z)
      ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j)
    change ‖(sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j‖ ≤ (H : ℝ) at href
    push_cast
    linarith
  have hc := gaussian_scalar_numerator_bound P.half (H + 1) z hz
  have hs := gaussian_nat_mul_bits (2 ^ P.half) (H + 1) (P.half + 1) (H + 1).size
    (by rw [Nat.size_pow]) (le_refl _)
  have hbits : GaussianScalarBits z (gaussianExpStageInputBits k s v) := by
    constructor
    · exact (Nat.size_le_size hc.1).trans (hs.trans (by change P.half + 1 + (H + 1).size ≤ P.half + (H + 1).size + 1; omega))
    · exact (Nat.size_le_size hc.2).trans (hs.trans (by change P.half + 1 + (H + 1).size ≤ P.half + (H + 1).size + 1; omega))
  refine ⟨hbits, ?_⟩
  have hsum : z.1.natAbs.size + z.2.natAbs.size ≤ 2 * gaussianExpStageInputBits k s v := by
    have h1 := hbits.1; have h2 := hbits.2; omega
  dsimp only [gaussianIntegerExpBits, gaussianExpStageBits]
  gcongr

/-- Generator-independent version of the existing resource proof.
Only the family's local error and raw table magnitude are required. -/
theorem gaussian_family_exp_stage_work_bits (T : GaussianTableFamily) (hT : GaussianTableFamilyAccurate T) (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianCompactPrecisions k s v
    let B := 2 ^ k * (s + 1) + 1
    let h := gaussianExpScale B
    let n := gaussianExpTerms B (P.last + 2)
    ∀ j : Fin (2 ^ k),
      let x := (gaussianFamilyExpInputs T d k s v input)[j.val]
      let r := gaussianExpIntegerRun x (2 ^ (P.half + h)) n
      let W := gaussianExpStageBits k s v
      (∀ i : ℕ, i < n → ∀ z ∈ gaussianExpIntegerWork x (2 ^ (P.half + h)) i, z.natAbs.size ≤ W) ∧
      (∀ i : ℕ, i < h → ∀ z ∈ gaussianIntegerSquareWork ⟨r.numerator, r.denominator⟩ i, z.natAbs.size ≤ W) ∧
      (∀ z ∈ gaussianIntegerExpWork P.half x B P.last, z.natAbs.size ≤ W) := by
  dsimp only
  let P := gaussianCompactPrecisions k s v
  intro j
  have hb := (gaussian_family_exp_stage_bounds T hT d k s v input hfit hP j).2
  obtain ⟨h1, h2, h3⟩ := gaussian_integer_exp_work_bits P.half
    (gaussianFamilyExpInputs T d k s v input)[j.val] (2 ^ k * (s + 1) + 1) P.last
  exact ⟨fun i hi z hz => (h1 i hi z hz).trans hb,
    fun i hi z hz => (h2 i hi z hz).trans hb, fun z hz => (h3 z hz).trans hb⟩

/-- The new direct table discharges the generic contract without any caller
certificate. The old table remains another valid instance of the interface. -/
theorem gaussian_direct_family_accurate : GaussianTableFamilyAccurate gaussianDirectTwiddles :=
  gaussian_direct_twiddles_error

theorem gaussian_array_family_accurate : GaussianTableFamilyAccurate gaussianArrayTwiddles := by
  intro b k l j
  rw [gaussian_array_twiddles_eq]
  exact gaussian_computed_twiddles_error b k l j

private theorem gaussian_log_work_mono (e u b L W : ℕ) (hLW : L ≤ W)
    (h : GaussianLogWorkBounded e u b L) : GaussianLogWorkBounded e u b W :=
  ⟨fun i hi z hz => (h.1 i hi z hz).trans hLW,
    fun i hi z hz => (h.2.1 i hi z hz).trans hLW,
    fun z hz => (h.2.2 z hz).trans hLW⟩

private theorem gaussian_exp_work_mono (a : ℕ) (x : GaussianDyadicScalar) (B b L W : ℕ)
    (hLW : L ≤ W) (h : GaussianExpWorkBounded a x B b L) : GaussianExpWorkBounded a x B b W :=
  ⟨fun i hi z hz => (h.1 i hi z hz).trans hLW,
    fun i hi z hz => (h.2.1 i hi z hz).trans hLW,
    fun z hz => (h.2.2 z hz).trans hLW⟩

private theorem gaussian_four_fft_work_mono (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (L W : ℕ) (hLW : L ≤ W)
    (h : GaussianFourFFTIntegerBounded d k s v t1 t2 t3 t4 x L) :
    GaussianFourFFTIntegerBounded d k s v t1 t2 t3 t4 x W := by
  exact ⟨gaussian_fft_integer_bound_mono _ _ _ _ _ _ hLW h.1,
    gaussian_fft_integer_bound_mono _ _ _ _ _ _ hLW h.2.1,
    gaussian_fft_integer_bound_mono _ _ _ _ _ _ hLW h.2.2.1,
    gaussian_fft_integer_bound_mono _ _ _ _ _ _ hLW h.2.2.2⟩

/-- The four existing numerical budgets fit a single cubic word envelope. -/
theorem gaussian_joined_numerical_budgets (k s v : ℕ) :
    gaussianSharedWorkBits k s v ≤ gaussianJoinedWorkBits k s v ∧
    gaussianLogStageBits k s v ≤ gaussianJoinedWorkBits k s v ∧
    gaussianExpStageBits k s v ≤ gaussianJoinedWorkBits k s v ∧
    2 * (gaussianCompactPrecisions k s v).first + s + 4 * k + 3 ≤ gaussianJoinedWorkBits k s v := by
  let A := gaussianKernelSize k s v
  have hA : 16 ≤ A := by dsimp only [A, gaussianKernelSize]; omega
  have hk : k ≤ A := by dsimp only [A, gaussianKernelSize]; omega
  have hs : s ≤ A := by dsimp only [A, gaussianKernelSize]; omega
  have hp := gaussian_kernel_precision_envelope k s v
  have hw := gaussian_kernel_word_envelopes k s v
  have h12 : A ≤ A ^ 2 := by nlinarith
  have h23 : A ^ 2 ≤ A ^ 3 := by nlinarith
  have hf : (gaussianCompactPrecisions k s v).first ≤ 16 * A := hp.1
  change _ ≤ 262144 * A ^ 3 ∧ _ ≤ 262144 * A ^ 3 ∧ _ ≤ 262144 * A ^ 3 ∧ _ ≤ 262144 * A ^ 3
  refine ⟨hp.2.2.2.2.trans ?_, hw.2.1.trans ?_, hw.2.2.2.trans ?_, ?_⟩
  · change 128 * A ≤ _; nlinarith only [h12, h23]
  · change 65536 * A ^ 2 ≤ _; nlinarith only [h23]
  · change 16384 * A ^ 3 ≤ _; omega
  · have hh : 2 * (gaussianCompactPrecisions k s v).first + s + 4 * k + 3 ≤ 40 * A := by omega
    exact hh.trans (by nlinarith only [h12, h23])

/-- G140: the counted integer values feeding each FFT are explicitly linked
to the generic analytic resource proof. No old table values are substituted. -/
theorem gaussian_family_numerical_work_bits (T : GaussianTableFamily) (hT : GaussianTableFamilyAccurate T)
    (d k s v : ℕ) (input : GaussianDyadicInput d) (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    GaussianNumericalWorkBounded T d k s v input (gaussianJoinedWorkBits k s v) := by
  let P := gaussianCompactPrecisions k s v
  let W := gaussianJoinedWorkBits k s v
  obtain ⟨hfft, hlog, hexp, hdef⟩ := gaussian_joined_numerical_budgets k s v
  have h4 := gaussian_four_fft_work_mono d k s v (T P.first k) (T P.log k) (T P.half k) (T P.last k)
    (gaussianReencode input P.first) _ (2 ^ W - 1)
    (Nat.sub_le_sub_right (pow_le_pow_right₀ (by norm_num) hfft) 1)
    (gaussian_family_four_fft_bits T hT d k s v input hfit hP)
  simp only [GaussianNumericalWorkBounded, gaussian_shift_reencode_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [GaussianFourFFTIntegerBounded, Vector.getElem_map,
      gaussian_counted_integer_log_value, gaussian_counted_integer_exp_value] using h4
  · intro j z hz
    exact (gaussian_family_defect_bits T hT d k s P.first input hP j z hz).trans hdef
  · intro j
    have h := gaussian_log_work_mono _ _ _ _ _ hlog
      (gaussian_family_log_stage_work_bits T hT d k s v input hP j)
    simpa only [gaussianFamilyLogInputs, Vector.getElem_map] using h
  · intro j
    have h := gaussian_exp_work_mono _ _ _ _ _ _ hexp
      (gaussian_family_exp_stage_work_bits T hT d k s v input hfit hP j)
    simpa only [gaussianFamilyExpInputs] using h

/-- G141: all numerical result fields come from the same generated tables. -/
theorem general_floor_joined_kernel_eq (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let P := gaussianCompactPrecisions k s v
    (generalFloorJoinedRun d k s v input).kernel =
      generalFloorIntegerKernelsPipeline d k s v (gaussianDirectTwiddles P.first k)
        (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
        (gaussianDirectTwiddles P.last k) (gaussianShiftReencode input P.first) := by
  have ht := fun b k => (gaussian_counted_direct_table_correct b k).1
  simp only [generalFloorJoinedRun, ht]

/-- G142: the resource-carrying driver keeps the original finite polynomial. -/
theorem general_floor_resource_residual (d t : ℕ) (input : GaussianDyadicInput d) :
    (generalFloorResourceRun d t input).kernel.output = generalFloorDirectPhaseOutput d t input ∧
    (0 < d →
      (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
      let a := (generalFloorResourceRun d t input).kernel.output
      (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
        ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
          circleCompletion (generalFloorInput (gaussianDyadicDecode input))
            (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
      (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
        (a.imagNumerator i).natAbs.size ≤ a.precision + 2)) := by
  have he : (generalFloorResourceRun d t input).kernel.output = generalFloorDirectPhaseOutput d t input := by
    dsimp only [generalFloorResourceRun, generalFloorDirectPhaseOutput]
    rw [general_floor_joined_kernel_eq]
  rw [he]
  exact ⟨rfl, general_floor_direct_phase_residual d t input⟩

private theorem gaussian_direct_phase_bound_mono (b l j L W : ℕ) (hLW : L ≤ W)
    (h : GaussianDirectPhaseWorkBounded b l j L) : GaussianDirectPhaseWorkBounded b l j W := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  exact ⟨fun i hi z hz => (h1 i hi z hz).trans hLW,
    fun i hi z hz => (h2 i hi z hz).trans hLW,
    fun z hz => (h3 z hz).trans hLW, fun z hz => (h4 z hz).trans hLW,
    fun i hi z hz => (h5 i hi z hz).trans hLW,
    fun i hi z hz => (h6 i hi z hz).trans hLW,
    fun z hz => (h7 z hz).trans hLW, fun z hz => (h8 z hz).trans hLW,
    fun z hz => (h9 z hz).trans hLW⟩

/-- The shared pi work remains covered even with no table entries. -/
theorem gaussian_direct_table_work_bits (b k : ℕ) :
    GaussianDirectTableWorkBounded b k (gaussianDirectPhaseBits b k) := by
  have hp := gaussian_integer_pi_bits (b + 4)
  have hpi : gaussianPiBits (b + 4) ≤ gaussianDirectPhaseBits b k := by
    apply hp.2.2.2.trans
    unfold gaussianDirectPhaseBits
    have hle : (b + 4 + 8) ^ 2 ≤ (b + k + 80) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith only [hle]
  have h5 : gaussianAtanBits 5 (b + 7) ≤ gaussianDirectPhaseBits b k := by
    apply le_trans (b := gaussianPiBits (b+4)) ?_ hpi
    simp only [gaussianPiBits, show b + 4 + 3 = b + 7 by omega]
    omega
  have h239 : gaussianAtanBits 239 (b + 7) ≤ gaussianDirectPhaseBits b k := by
    apply le_trans (b := gaussianPiBits (b+4)) ?_ hpi
    simp only [gaussianPiBits, show b + 4 + 3 = b + 7 by omega]
    omega
  refine ⟨fun i hi z hz => ((gaussian_atan_integer_work_bits 5 (b + 7)).2 i hi z hz).trans h5,
    fun i hi z hz => ((gaussian_atan_integer_work_bits 239 (b + 7)).2 i hi z hz).trans h239,
    fun z hz => (hp.2.2.1 z hz).trans hpi, ?_⟩
  intro l j
  exact gaussian_direct_phase_bound_mono _ _ _ _ _
    (by unfold gaussianDirectPhaseBits; exact Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left (by omega) 2))
    (gaussian_direct_phase_work_bits b l.val j)

private theorem gaussian_direct_table_bound_mono (b k L W : ℕ) (hLW : L ≤ W)
    (h : GaussianDirectTableWorkBounded b k L) : GaussianDirectTableWorkBounded b k W :=
  ⟨fun i hi z hz => (h.1 i hi z hz).trans hLW,
    fun i hi z hz => (h.2.1 i hi z hz).trans hLW,
    fun z hz => (h.2.2.1 z hz).trans hLW,
    fun l j => gaussian_direct_phase_bound_mono _ _ _ _ _ hLW (h.2.2.2 l j)⟩

/-- All four phase precisions and levels fit the common cubic budget. -/
theorem gaussian_joined_table_budget (k s v b : ℕ)
    (hb : b ∈ [(gaussianCompactPrecisions k s v).first, (gaussianCompactPrecisions k s v).log,
      (gaussianCompactPrecisions k s v).half, (gaussianCompactPrecisions k s v).last]) :
    gaussianDirectPhaseBits b k ≤ gaussianJoinedWorkBits k s v := by
  let A := gaussianKernelSize k s v
  have hA : 16 ≤ A := by dsimp only [A, gaussianKernelSize]; omega
  have hk : k ≤ A := by dsimp only [A, gaussianKernelSize]; omega
  have hp := gaussian_kernel_precision_envelope k s v
  have hbA : b ≤ 16 * A := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2.1
    · exact hp.2.2.2.1
  have hsum : b + k + 80 ≤ 22 * A := by omega
  have hsquare := Nat.pow_le_pow_left hsum 2
  have hcube : A ^ 2 ≤ A ^ 3 := by nlinarith
  change 512 * (b + k + 80) ^ 2 ≤ 262144 * A ^ 3
  nlinarith only [hsquare, hcube]

/-- G143: direct tables and their true numerical samples share one word
budget, rather than adding unrelated generator-specific certificates. -/
theorem gaussian_joined_direct_work_bits (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianCompactPrecisions k s v
    let W := gaussianJoinedWorkBits k s v
    GaussianNumericalWorkBounded gaussianDirectTwiddles d k s v input W ∧
    (∀ b ∈ [P.first, P.log, P.half, P.last], GaussianDirectTableWorkBounded b k W) := by
  refine ⟨gaussian_family_numerical_work_bits gaussianDirectTwiddles gaussian_direct_family_accurate
    d k s v input hfit hP, ?_⟩
  intro b hb
  exact gaussian_direct_table_bound_mono b k _ _ (gaussian_joined_table_budget k s v b hb)
    (gaussian_direct_table_work_bits b k)


/-- Exact arithmetic scopes of the four FFTs and counted log/exp calls in
one numerical run. These identities do not assume any input validity. -/
theorem gaussian_integer_kernel_arithmetic (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) :
    let r := generalFloorIntegerKernelsPipeline d k s v t1 t2 t3 t4 x
    (r.fftArithmetic.multiplications = 8 * k * 2 ^ k ∧
     r.fftArithmetic.additions = 12 * k * 2 ^ k ∧ r.fftArithmetic.divisions = 4 * k * 2 ^ k) ∧
    (r.logArithmetic.multiplications = 12 * r.logTerms + 5 * 2 ^ k ∧
     r.logArithmetic.additions = 2 * r.logTerms + 2 * 2 ^ k ∧ r.logArithmetic.divisions = 2 ^ k) ∧
    (r.expArithmetic.multiplications = 8 * r.expTerms + 5 * r.expSquarings + 2 * 2 ^ k ∧
     r.expArithmetic.additions = 4 * r.expTerms + 2 * r.expSquarings ∧ r.expArithmetic.divisions = 2 * 2 ^ k) := by
  have heq := general_floor_integer_kernels_pipeline_eq d k s v t1 t2 t3 t4 x
  have hlogeq := general_floor_log_integer_pipeline_eq d k s v t1 t2 t3 t4 x
  have hf := general_floor_shared_fft_arithmetic d k s v t1 t2 t3 t4 x
  have hl := general_floor_integer_log_arithmetic d k s v t1 t2 t3 t4 x
  have he := general_floor_integer_exp_arithmetic d k s v t1 t2 t3 t4 x
  dsimp only at he ⊢
  refine ⟨?_, ?_, ?_⟩
  · simpa only [heq.2.1, hlogeq.2] using hf
  · simpa only [heq.2.2.1, heq.2.2.2] using hl
  · rw [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2]
    constructor
    · ring
    · constructor
      · ring
      · rfl

/-- Four actual counted tables, including their four pi computations. -/
theorem gaussian_joined_table_arithmetic (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let P := gaussianCompactPrecisions k s v
    let S := P.first + P.log + P.half + P.last
    let N := 2 ^ k
    let c := (generalFloorJoinedRun d k s v input).tableArithmetic
    c.multiplications = 14 * S + 412 + (N - 1) * (8 * S + 2620) ∧
    c.additions = 2 * S + 60 + (N - 1) * (4 * S + 1288) ∧
    c.divisions = 20 * (N - 1) := by
  have hm := fun b k => (gaussian_counted_direct_table_correct b k).2.1
  have ha := fun b k => (gaussian_counted_direct_table_correct b k).2.2.1
  have hd := fun b k => (gaussian_counted_direct_table_correct b k).2.2.2
  simp only [generalFloorJoinedRun, gaussianAddArithmetic, hm, ha, hd]
  constructor
  · ring
  · constructor <;> ring

/-- G144: exact combined ledger from these four stored tables and this
numerical run. The named-core scope is not silently enlarged to total cost. -/
theorem general_floor_joined_arithmetic (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let P := gaussianCompactPrecisions k s v
    let S := P.first + P.log + P.half + P.last
    let N := 2 ^ k
    let r := generalFloorJoinedRun d k s v input
    let L := r.kernel.logTerms
    let E := r.kernel.expTerms
    let Q := r.kernel.expSquarings
    r.tableArithmetic.multiplications = 14 * S + 412 + (N - 1) * (8 * S + 2620) ∧
    r.tableArithmetic.additions = 2 * S + 60 + (N - 1) * (4 * S + 1288) ∧
    r.tableArithmetic.divisions = 20 * (N - 1) ∧
    r.coreArithmetic.multiplications = 14 * S + 412 + (N - 1) * (8 * S + 2620) +
      8 * k * N + 12 * L + 8 * E + 5 * Q + 7 * N ∧
    r.coreArithmetic.additions = 2 * S + 60 + (N - 1) * (4 * S + 1288) +
      12 * k * N + 2 * L + 4 * E + 2 * Q + 2 * N ∧
    r.coreArithmetic.divisions = 20 * (N - 1) + 4 * k * N + 3 * N := by
  let P := gaussianCompactPrecisions k s v
  let r := generalFloorJoinedRun d k s v input
  have heq := general_floor_joined_kernel_eq d k s v input
  have hc := gaussian_integer_kernel_arithmetic d k s v
    (gaussianDirectTwiddles P.first k) (gaussianDirectTwiddles P.log k)
    (gaussianDirectTwiddles P.half k) (gaussianDirectTwiddles P.last k)
    (gaussianShiftReencode input P.first)
  rw [← heq] at hc
  obtain ⟨hf, hl, he⟩ := hc
  have ht := gaussian_joined_table_arithmetic d k s v input
  refine ⟨ht.1, ht.2.1, ht.2.2, ?_, ?_, ?_⟩
  · change r.tableArithmetic.multiplications + (r.kernel.fftArithmetic.multiplications +
      (r.kernel.logArithmetic.multiplications + r.kernel.expArithmetic.multiplications)) = _
    rw [ht.1, hf.1, hl.1, he.1]
    ring
  · change r.tableArithmetic.additions + (r.kernel.fftArithmetic.additions +
      (r.kernel.logArithmetic.additions + r.kernel.expArithmetic.additions)) = _
    rw [ht.2.1, hf.2.1, hl.2.1, he.2.1]
    ring
  · change r.tableArithmetic.divisions + (r.kernel.fftArithmetic.divisions +
      (r.kernel.logArithmetic.divisions + r.kernel.expArithmetic.divisions)) = _
    rw [ht.2.2, hf.2.2, hl.2.2, he.2.2]
    ring

/-- Actual log cutoff sum and actual exp loop lengths of the joined run. -/
theorem gaussian_joined_loop_bounds (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let r := generalFloorJoinedRun d k s v input
    let A := gaussianKernelSize k s v
    r.kernel.logTerms ≤ 128 * 2 ^ k * A ∧
    r.kernel.expTerms ≤ 32 * 2 ^ k * A ∧ r.kernel.expSquarings ≤ 2 * 2 ^ k * A := by
  let P := gaussianCompactPrecisions k s v
  let A := gaussianKernelSize k s v
  let B := 2 ^ k * (s + 1) + 1
  let t1 := gaussianDirectTwiddles P.first k
  let t2 := gaussianDirectTwiddles P.log k
  let t3 := gaussianDirectTwiddles P.half k
  let t4 := gaussianDirectTwiddles P.last k
  let x := gaussianShiftReencode input P.first
  have hL := (gaussian_family_log_stage_arithmetic gaussianDirectTwiddles gaussian_direct_family_accurate
    d k s v input hP).1
  have heq := general_floor_integer_kernels_pipeline_eq d k s v t1 t2 t3 t4 x
  have he := general_floor_integer_exp_arithmetic d k s v t1 t2 t3 t4 x
  have hw := gaussian_kernel_word_envelopes k s v
  have hA : 16 ≤ A := by dsimp only [A, gaussianKernelSize]; omega
  have hB : B + 1 ≤ A := by dsimp only [A, B, gaussianKernelSize]; omega
  have hscale : gaussianExpScale B ≤ 2 * A := by
    have hs := gaussian_size_le_value (B + 1)
    unfold gaussianExpScale
    omega
  dsimp only
  rw [general_floor_joined_kernel_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [heq.2.2.2]
    dsimp only [x]
    rw [gaussian_shift_reencode_eq]
    exact hL.trans (by have hh := Nat.mul_le_mul_left (2 ^ k) hw.1; nlinarith only [hh])
  · rw [he.1]
    have hh := Nat.mul_le_mul_left (2 ^ k) hw.2.2.1
    nlinarith only [hh]
  · rw [he.2.1]
    have hh := Nat.mul_le_mul_left (2 ^ k) hscale
    nlinarith only [hh]

/-- G145: O(N A) bounds for the actual named-core integer operations.
They exclude the explicitly separate initialization/control/bit primitives. -/
theorem general_floor_joined_core_bound (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let A := gaussianKernelSize k s v
    let r := generalFloorJoinedRun d k s v input
    r.coreArithmetic.multiplications ≤ 4096 * 2 ^ k * A ∧
    r.coreArithmetic.additions ≤ 2048 * 2 ^ k * A ∧
    r.coreArithmetic.divisions ≤ 6 * 2 ^ k * A := by
  let P := gaussianCompactPrecisions k s v
  let S := P.first + P.log + P.half + P.last
  let N := 2 ^ k
  let A := gaussianKernelSize k s v
  let r := generalFloorJoinedRun d k s v input
  have hA : 16 ≤ A := by dsimp only [A, gaussianKernelSize]; omega
  have hk : k ≤ A := by dsimp only [A, gaussianKernelSize]; omega
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hp := gaussian_kernel_precision_envelope k s v
  have hS : S ≤ 64 * A := by
    have h1 : P.first ≤ 16 * A := hp.1
    have h2 : P.log ≤ 16 * A := hp.2.1
    have h3 : P.half ≤ 16 * A := hp.2.2.1
    have h4 : P.last ≤ 16 * A := hp.2.2.2.1
    dsimp only [S]; omega
  have ht := gaussian_joined_table_arithmetic d k s v input
  have hm0 : 14 * S + 412 ≤ 922 * A := by omega
  have hm1 : 8 * S + 2620 ≤ 676 * A := by omega
  have ha0 : 2 * S + 60 ≤ 132 * A := by omega
  have ha1 : 4 * S + 1288 ≤ 337 * A := by omega
  have hnm := Nat.mul_le_mul_left N hm0
  have hna := Nat.mul_le_mul_left N ha0
  have hnm1 := Nat.mul_le_mul (Nat.sub_le N 1) hm1
  have hna1 := Nat.mul_le_mul (Nat.sub_le N 1) ha1
  have hnm0 : 14 * S + 412 ≤ N * (14 * S + 412) := Nat.le_mul_of_pos_left _ (by omega)
  have hna0 : 2 * S + 60 ≤ N * (2 * S + 60) := Nat.le_mul_of_pos_left _ (by omega)
  have htm : r.tableArithmetic.multiplications ≤ 1598 * N * A := by
    rw [ht.1]
    change 14 * S + 412 + (N - 1) * (8 * S + 2620) ≤ _
    nlinarith only [hnm, hnm1, hnm0]
  have hta : r.tableArithmetic.additions ≤ 469 * N * A := by
    rw [ht.2.1]
    change 2 * S + 60 + (N - 1) * (4 * S + 1288) ≤ _
    nlinarith only [hna, hna1, hna0]
  have hc := general_floor_joined_arithmetic d k s v input
  obtain ⟨hL, hE, hQ⟩ := gaussian_joined_loop_bounds d k s v input hP
  change r.kernel.logTerms ≤ 128 * N * A at hL
  change r.kernel.expTerms ≤ 32 * N * A at hE
  change r.kernel.expSquarings ≤ 2 * N * A at hQ
  have hkN := Nat.mul_le_mul_right N hk
  have hAN := Nat.mul_le_mul_left N hA
  have hsub : N - 1 ≤ N := Nat.sub_le N 1
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hc.2.2.2.1, ← ht.1]
    change r.tableArithmetic.multiplications + 8 * k * N + 12 * r.kernel.logTerms +
      8 * r.kernel.expTerms + 5 * r.kernel.expSquarings + 7 * N ≤ 4096 * N * A
    nlinarith only [htm, hL, hE, hQ, hkN, hAN]
  · rw [hc.2.2.2.2.1, ← ht.2.1]
    change r.tableArithmetic.additions + 12 * k * N + 2 * r.kernel.logTerms +
      4 * r.kernel.expTerms + 2 * r.kernel.expSquarings + 2 * N ≤ 2048 * N * A
    nlinarith only [hta, hL, hE, hQ, hkN, hAN]
  · rw [hc.2.2.2.2.2]
    change 20 * (N - 1) + 4 * k * N + 3 * N ≤ 6 * N * A
    nlinarith only [hsub, hkN, hAN]

/-- G146: the omitted huge divisor cannot affect a quotient already forced
to 0 or -1 by the numerator bit length. The negative case is floor division. -/
theorem gaussian_short_shift_scalar_eq (e b : ℕ) (n : ℤ) :
    gaussianShortShiftScalar e b n = gaussianShiftScalar e b n := by
  unfold gaussianShortShiftScalar gaussianShiftScalar
  split_ifs with heb hbits hneg
  · rfl
  · have hn : |n| < (2 : ℤ) ^ (e - b) := by
      have hi : (n.natAbs : ℤ) < ((2 ^ (e - b) : ℕ) : ℤ) :=
        Int.ofNat_lt.mpr (Nat.size_le.mp hbits)
      simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using hi
    rw [abs_of_neg hneg] at hn
    exact (Int.ediv_eq_neg_one_of_neg_of_le hneg hn.le).symm
  · have hn : |n| < (2 : ℤ) ^ (e - b) := by
      have hi : (n.natAbs : ℤ) < ((2 ^ (e - b) : ℕ) : ℤ) :=
        Int.ofNat_lt.mpr (Nat.size_le.mp hbits)
      simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using hi
    have hnon : 0 ≤ n := by omega
    rw [abs_of_nonneg hnon] at hn
    exact (Int.ediv_eq_zero_of_lt hnon hn).symm
  · rfl

/-- Per-scalar data words include the supplied exponents and selected
branch operands; no bound proportional to the source exponent is required. -/
theorem gaussian_short_shift_work_bits (e b : ℕ) (n : ℤ) :
    ∀ z ∈ gaussianShortShiftWork e b n,
      z.natAbs.size ≤ n.natAbs.size + b + e.size + b.size + 4 := by
  let U := n.natAbs.size + b + e.size + b.size + 4
  have hv : (gaussianShortShiftScalar e b n).natAbs.size ≤ n.natAbs.size + b := by
    rw [gaussian_short_shift_scalar_eq]
    exact (gaussian_shift_scalar_bits e b n).trans (by omega)
  have hsize := gaussian_size_le_value n.natAbs.size
  have hprefix : ∀ z ∈ ([n, (e : ℤ), (b : ℤ), (n.natAbs.size : ℤ)] : List ℤ), z.natAbs.size ≤ U := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      norm_num only [Int.natAbs_natCast] <;> dsimp only [U] <;> omega
  intro z hz
  change z.natAbs.size ≤ U
  by_cases heb : e ≤ b
  · have hd : (b - e).size ≤ b.size := Nat.size_le_size (Nat.sub_le b e)
    have hp : ((2 : ℤ) ^ (b - e)).natAbs.size ≤ b + 1 := by
      norm_num only [Int.natAbs_pow, Int.natAbs_natCast, Nat.size_pow]
      omega
    simp only [gaussianShortShiftWork, if_pos heb, List.mem_append] at hz
    rcases hz with h | h
    · exact hprefix z h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> norm_num only [Int.natAbs_natCast] <;> dsimp only [U] <;> omega
  · have hd : (e - b).size ≤ e.size := Nat.size_le_size (Nat.sub_le e b)
    by_cases hsmall : n.natAbs.size ≤ e - b
    · have hshort : (if n < 0 then (-1 : ℤ) else 0).natAbs.size ≤ 1 := by
        split_ifs <;> decide
      simp only [gaussianShortShiftWork, if_neg heb, if_pos hsmall, List.mem_append] at hz
      rcases hz with h | h
      · exact hprefix z h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> norm_num only [Int.natAbs_natCast] <;> dsimp only [U] <;> omega
    · have hp : ((2 : ℤ) ^ (e - b)).natAbs.size ≤ n.natAbs.size := by
        norm_num only [Int.natAbs_pow, Int.natAbs_natCast, Nat.size_pow]
        omega
      simp only [gaussianShortShiftWork, if_neg heb, if_neg hsmall, List.mem_append] at hz
      rcases hz with h | h
      · exact hprefix z h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> norm_num only [Int.natAbs_natCast] <;> dsimp only [U] <;> omega

/-- G147: the finite source itself supplies every conversion word bound. -/
theorem gaussian_source_work_bits (d b : ℕ) (input : GaussianDyadicInput d) :
    GaussianSourceWorkBounded input b := by
  intro i
  let S := ∑ j : Fin (d + 1), ((input.realNumerator j).natAbs.size + (input.imagNumerator j).natAbs.size)
  have hi : (input.realNumerator i).natAbs.size + (input.imagNumerator i).natAbs.size ≤ S :=
    Finset.single_le_sum (f := fun j : Fin (d + 1) =>
      (input.realNumerator j).natAbs.size + (input.imagNumerator j).natAbs.size)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hr : (input.realNumerator i).natAbs.size ≤ S := by omega
  have him : (input.imagNumerator i).natAbs.size ≤ S := by omega
  constructor
  · intro z hz
    apply (gaussian_short_shift_work_bits input.precision b (input.realNumerator i) z hz).trans
    change (input.realNumerator i).natAbs.size + b + input.precision.size + b.size + 4 ≤
      S + b + input.precision.size + b.size + 4
    omega
  · intro z hz
    apply (gaussian_short_shift_work_bits input.precision b (input.imagNumerator i) z hz).trans
    change (input.imagNumerator i).natAbs.size + b + input.precision.size + b.size + 4 ≤
      S + b + input.precision.size + b.size + 4
    omega

/-- Exact re-encoding, not a fresh approximation to the finite source. -/
theorem gaussian_short_shift_reencode_eq (d b : ℕ) (input : GaussianDyadicInput d) :
    gaussianShortShiftReencode input b = gaussianShiftReencode input b := by
  funext i
  exact Prod.ext (gaussian_short_shift_scalar_eq input.precision b (input.realNumerator i))
    (gaussian_short_shift_scalar_eq input.precision b (input.imagNumerator i))

/-- The entire arbitrary-grid result is unchanged, including all counters. -/
theorem general_floor_short_joined_eq (d k s v : ℕ) (input : GaussianDyadicInput d) :
    generalFloorShortJoinedRun d k s v input = generalFloorJoinedRun d k s v input := by
  simp only [generalFloorShortJoinedRun, generalFloorJoinedRun, gaussian_short_shift_reencode_eq]

/-- G148: the sufficient-grid driver preserves all numerical and ledger data. -/
theorem general_floor_short_resource_eq (d t : ℕ) (input : GaussianDyadicInput d) :
    generalFloorShortResourceRun d t input = generalFloorResourceRun d t input := by
  simp only [generalFloorShortResourceRun, generalFloorResourceRun, general_floor_short_joined_eq]

/-- G149: a single original-input consumer joins correctness and the audited
scopes of this generated integer execution. No total-runtime claim is made. -/
theorem general_floor_short_resource_certificate (d t : ℕ) (input : GaussianDyadicInput d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let P := gaussianCompactPrecisions k s v
    let A := gaussianKernelSize k s v
    let W := gaussianJoinedWorkBits k s v
    let r := generalFloorShortResourceRun d t input
    let a := r.kernel.output
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
        circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    GaussianNumericalWorkBounded gaussianDirectTwiddles d k s v input W ∧
    (∀ b ∈ [P.first, P.log, P.half, P.last], GaussianDirectTableWorkBounded b k W) ∧
    GaussianSourceWorkBounded input P.first ∧
    r.coreArithmetic.multiplications ≤ 4096 * 2 ^ k * A ∧
    r.coreArithmetic.additions ≤ 2048 * 2 ^ k * A ∧
    r.coreArithmetic.divisions ≤ 6 * 2 ^ k * A := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  have hgrid := gaussian_sqrt_grid_sufficient d s hd (by dsimp only [s]; omega)
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := hgrid.2.1
    change 2 * d < 2 ^ k at h
    omega
  have hres := (general_floor_resource_residual d t input).2 hd hP
  have hwork := gaussian_joined_direct_work_bits d k s v input hfit hP
  have hcore := general_floor_joined_core_bound d k s v input hP
  dsimp only
  rw [general_floor_short_resource_eq]
  exact ⟨hres.1, hres.2.1, hwork.1, hwork.2,
    gaussian_source_work_bits d (gaussianCompactPrecisions k s v).first input,
    hcore.1, hcore.2.1, hcore.2.2⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

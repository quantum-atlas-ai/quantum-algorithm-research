import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedResourceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimized
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitIntegration
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Resource proofs for the actual new precision selector. Every stage is
identified with the executed finite values before reusing an error or size bound. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem gaussian_optimized_split_core_value (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianOptimizedSplitCore a x B b).value = gaussianSplitExp a x B b := by
  have h : (gaussianOptimizedSplitCore a x B b).value =
      (gaussianCountedSplitExp a x B b).value := rfl
  exact h.trans (gaussian_counted_split_exp_correct a B b x).1

private theorem optimized_counted_log_value (e u b : ℕ) :
    (gaussianCountedIntegerLog e u b).value = gaussianIntegerDyadicLog e u b := by
  rw [gaussian_counted_integer_log_value, gaussian_integer_dyadic_log_eq]

private theorem optimized_table_value (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

/-- The returned first FFT is the benchmark's actual finite sampling call. -/
theorem gaussian_optimized_resource_first_eq (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let P := gaussianOptimizedPrecisions k s v
    (generalFloorOptimizedResourceRun d k s v input).first =
      generalFloorIntegerSamples d k P.first (gaussianDirectTwiddles P.first k)
        (gaussianShortShiftReencode input P.first) := by
  dsimp only [generalFloorOptimizedResourceRun, generalFloorIntegerSamples]
  rw [optimized_table_value, gaussian_shared_positive_fft_eq]

/-- These log values belong to the retained first FFT and counted integer loops. -/
theorem gaussian_optimized_resource_logs_eq (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let P := gaussianOptimizedPrecisions k s v
    ∀ j : Fin (2 ^ k),
      (generalFloorOptimizedResourceRun d k s v input).logs[j.val].value =
        (generalFloorIntegerLogSamples d k s P.log (gaussianDirectTwiddles P.first k)
          (gaussianShortShiftReencode input P.first))[j.val] := by
  dsimp only
  intro j
  dsimp only [generalFloorOptimizedResourceRun, generalFloorIntegerLogSamples]
  simp only [Vector.getElem_map, gaussian_counted_integer_log_value,
    optimized_table_value, gaussian_shared_positive_fft_eq]
  rfl

/-- The same normalised second transform at the new local accuracy target. -/
theorem gaussian_optimized_resource_second_eq (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let P := gaussianOptimizedPrecisions k s v
    let u := P.last + 2 * (s + 1) + 3
    let r := gaussianFFTPrecision k (s + 1) u
    (generalFloorOptimizedResourceRun d k s v input).second =
      generalFloorIntegerLogFFT d k s r (gaussianDirectTwiddles P.first k)
        (gaussianDirectTwiddles P.log k) (gaussianShortShiftReencode input P.first) := by
  dsimp only [generalFloorOptimizedResourceRun, generalFloorIntegerLogFFT,
    generalFloorIntegerLogSamples, generalFloorIntegerSamples, gaussianOptimizedPrecisions]
  simp only [Vector.getElem_map, gaussian_counted_integer_log_value,
    optimized_table_value, gaussian_shared_positive_fft_eq, gaussian_shared_fft_eq]

/-- No old-selector resource theorem is substituted for the new third FFT. -/
theorem gaussian_optimized_resource_third_eq (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let P := gaussianOptimizedPrecisions k s v
    (generalFloorOptimizedResourceRun d k s v input).third =
      generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
        (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
        (gaussianShortShiftReencode input P.first) := by
  dsimp only [generalFloorOptimizedResourceRun, generalFloorOptimizedHalfRun]
  simp only [Vector.getElem_map, optimized_counted_log_value, optimized_table_value]

/-- G180: all output integers and their common exponent are retained exactly. -/
theorem gaussian_optimized_resource_output_eq (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let P := gaussianOptimizedPrecisions k s v
    let r := generalFloorOptimizedResourceRun d k s v input
    r.output = generalFloorOptimizedOutput d k s v (gaussianDirectTwiddles P.first k)
      (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
      (gaussianDirectTwiddles P.last k) (gaussianShortShiftReencode input P.first) := by
  dsimp only [generalFloorOptimizedResourceRun, generalFloorOptimizedOutput,
    generalFloorOptimizedFourierRun, generalFloorOptimizedExpSamples,
    generalFloorOptimizedHalfRun]
  simp only [Vector.getElem_map, optimized_counted_log_value, optimized_table_value,
    gaussian_optimized_split_core_value]

/-- The retained split-core samples equal the certified fourth-FFT inputs. -/
theorem gaussian_optimized_resource_samples_eq (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let P := gaussianOptimizedPrecisions k s v
    ∀ j : Fin (2 ^ k),
      (generalFloorOptimizedResourceRun d k s v input).samples[j.val].value =
        (generalFloorOptimizedExpSamples d k s v (gaussianDirectTwiddles P.first k)
          (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
          (gaussianShortShiftReencode input P.first))[j.val] := by
  dsimp only
  intro j
  dsimp only [generalFloorOptimizedResourceRun, generalFloorOptimizedExpSamples,
    generalFloorOptimizedHalfRun]
  simp only [Vector.getElem_map, optimized_counted_log_value, optimized_table_value,
    gaussian_optimized_split_core_value]

/-- G181: no FFT operand or pre-division product has an H-sized word budget. -/
theorem gaussian_optimized_four_fft_work (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    GaussianOptimizedFourFFTWorkBounded d k s v input (256 * (k + s + v + 16)) := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let W := 256 * A
  let r := generalFloorOptimizedResourceRun d k s v input
  let x := gaussianShortShiftReencode input P.first
  let T : GaussianTableFamily := fun b k => (gaussianCountedDirectTable b k).table
  have hT : GaussianTableFamilyAccurate T := by
    intro b k l j
    dsimp only [T]
    rw [optimized_table_value]
    exact gaussian_direct_twiddles_error b k l j
  have ht (b : ℕ) (l : Fin k) (j : Fin (2 ^ l.val)) :
      GaussianScalarBound (T b k l j) (2 ^ b) := (hT b k l j).2
  have hx := gaussian_optimized_reencode_error d P.first input
  have hlognorm (j : Fin (2 ^ k)) : ‖gaussianScalarDecode P.log r.logs[j.val].value‖ ≤ (s : ℝ) + 3 := by
    have he := (general_floor_integer_log_samples_error d k s P.log
      (gaussianDirectTwiddles P.first k) x (gaussianDyadicDecode input) hfit hP hx
      (fun l i => (gaussian_direct_twiddles_error P.first k l i).1) j).2
    rw [← gaussian_optimized_resource_logs_eq d k s v input j] at he
    have href := gaussian_floor_log_reference_bound d k s (gaussianDyadicDecode input) hP j
    have herr : 2 / (2 : ℝ) ^ P.log ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have hn := norm_le_norm_sub_add (gaussianScalarDecode P.log r.logs[j.val].value)
      (generalFloorLogReference k s (gaussianDyadicDecode input) j)
    push_cast at href
    linarith
  have hcoeffnorm (j : Fin (2 ^ k)) :
      ‖gaussianScalarDecode (P.log + k) r.second.values[j.val]‖ ≤ (s : ℝ) + 2 := by
    let u := P.last + 2 * (s + 1) + 3
    let target := gaussianFFTPrecision k (s + 1) u
    have he := general_floor_integer_log_fft_error d k s target
      (gaussianDirectTwiddles P.first k) (gaussianDirectTwiddles P.log k) x
      (gaussianDyadicDecode input) hfit hP hx
      (fun l i => (gaussian_direct_twiddles_error P.first k l i).1)
      (fun l i => (gaussian_direct_twiddles_error P.log k l i).1) j
    rw [← gaussian_optimized_resource_second_eq d k s v input] at he
    change ‖gaussianScalarDecode (P.log + k) r.second.values[j.val] -
      (radixTwoNormalisedFourier k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 j‖ ≤
        1 / (2 : ℝ) ^ (target + k) at he
    have href := gaussian_normalised_fft_norm k (generalFloorLogReference k s (gaussianDyadicDecode input))
      (s + 1 : ℕ) (gaussian_floor_log_reference_bound d k s (gaussianDyadicDecode input) hP) j
    have herr : 1 / (2 : ℝ) ^ (target + k) ≤ 1 :=
      (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    have hn := norm_le_norm_sub_add (gaussianScalarDecode (P.log + k) r.second.values[j.val])
      ((radixTwoNormalisedFourier k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 j)
    push_cast at href
    linarith
  have hbinsnorm (j : Fin (2 ^ k)) : ‖gaussianScalarDecode P.half r.bins[j.val]‖ ≤ (s : ℝ) + 2 := by
    change ‖gaussianScalarDecode ((P.log + k) + 1) (gaussianHalfBins k r.second.values)[j.val]‖ ≤ _
    rw [gaussian_half_bins_exact]
    exact gaussian_half_reference_norm k _ ((s : ℝ) + 2) (by positivity) hcoeffnorm j
  have hexpnorm (j : Fin (2 ^ k)) :
      ‖gaussianScalarDecode P.last r.samples[j.val].value‖ ≤ (2 : ℝ) ^ (2 * (s + 1) + 2) := by
    have he := gaussian_optimized_exp_error d k s v input hfit hP j
    rw [← gaussian_optimized_resource_samples_eq d k s v input j] at he
    let z := (sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 j
    have href : ‖Complex.exp z‖ ≤ (2 : ℝ) ^ (2 * (s + 1)) := by
      rw [Complex.norm_exp]
      apply (Real.exp_le_exp.mpr ?_).trans (gaussian_exp_nat_real_bound (s + 1))
      exact (le_abs_self _).trans (by simpa only [Nat.cast_add, Nat.cast_one] using
        gaussian_floor_half_real_bound d k s (gaussianDyadicDecode input) hP j)
    have herr : 3 / (2 : ℝ) ^ P.last ≤ 3 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have hn := norm_le_norm_sub_add (gaussianScalarDecode P.last r.samples[j.val].value) (Complex.exp z)
    have hp : (1 : ℝ) ≤ 2 ^ (2 * (s + 1)) := one_le_pow₀ (by norm_num)
    rw [pow_add]
    norm_num only [pow_two]
    nlinarith
  have hsmall : (s : ℝ) + 3 ≤ (2 : ℝ) ^ (s + 3).size := by
    exact_mod_cast (Nat.lt_size_self (s + 3)).le
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at henv
  have hsize : (s + 3).size ≤ s + 3 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hW1 : 2 * P.first + 2 * k + 3 ≤ W := by dsimp only [W, A] at ⊢ henv; omega
  have hW2 : 2 * P.log + (s + 3).size + 2 * k + 3 ≤ W := by dsimp only [W, A] at ⊢ henv; omega
  have hW3 : 2 * P.half + (s + 3).size + 2 * k + 3 ≤ W := by dsimp only [W, A] at ⊢ henv; omega
  have hW4 : 2 * P.last + (2 * (s + 1) + 2) + 2 * k + 3 ≤ W := by dsimp only [W, A] at ⊢ henv; omega
  change GaussianFFTIntegerBounded ((2 : ℤ) ^ P.first) k (T P.first k)
    (fun j => gaussianScalarConj (if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.log) k (T P.log k) (fun j => r.logs[j.val].value) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.half) k (T P.half k) (fun j => gaussianScalarConj r.bins[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.last) k (T P.last k) (fun j => r.samples[j.val].value) (2 ^ W - 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := gaussian_family_first_fft_bits T hT d k P.first input hP
    apply gaussian_fft_integer_bound_mono _ k _ _ _ _
      (Nat.sub_le_sub_right (pow_le_pow_right₀ (by norm_num) hW1) 1)
    dsimp only [x]
    rw [gaussian_short_shift_reencode_eq, gaussian_shift_reencode_eq]
    exact h
  · exact gaussian_fft_bits_from_norm P.log k (s + 3).size W _ _
      (fun j => (hlognorm j).trans hsmall) (ht P.log) hW2
  · apply gaussian_fft_bits_from_norm P.half k (s + 3).size W _ _ ?_ (ht P.half) hW3
    intro j
    rw [gaussian_scalar_decode_conj, norm_star]
    exact (hbinsnorm j).trans (by linarith)
  · exact gaussian_fft_bits_from_norm P.last k (2 * (s + 1) + 2) W _ _ hexpnorm (ht P.last) hW4

/-- G182: actual log inputs are positive, and both fraction-free loops have
parameter-polynomial data words at the new working precision. -/
theorem gaussian_optimized_log_work (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianOptimizedPrecisions k s v
    let r := generalFloorOptimizedResourceRun d k s v input
    ∀ j : Fin (2 ^ k),
      let u := (gaussianIntegerDefect P.first s r.first.values[j.val]).toNat
      0 < u ∧ u.size ≤ 128 * (k + s + v + 16) ∧
      r.logs[j.val].terms ≤ 512 * (k + s + v + 16) ∧
      GaussianLogWorkBounded (2 * P.first + s) u P.log
        (65536 * (128 * (k + s + v + 16)) ^ 2) := by
  dsimp only
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let r := generalFloorOptimizedResourceRun d k s v input
  let x := gaussianShortShiftReencode input P.first
  let e := 2 * P.first + s
  let W := 65536 * (128 * A) ^ 2
  intro j
  let w := gaussianIntegerDefect P.first s r.first.values[j.val]
  let u := w.toNat
  let n := gaussianLogTerms e u (P.log + 2)
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at henv
  have hx := gaussian_optimized_reencode_error d P.first input
  have hposw : 0 < w := by
    change 0 < gaussianIntegerDefect P.first s
      (generalFloorOptimizedResourceRun d k s v input).first.values[j.val]
    rw [gaussian_optimized_resource_first_eq]
    exact (general_floor_integer_log_samples_error d k s P.log (gaussianDirectTwiddles P.first k)
      x (gaussianDyadicDecode input) hfit hP hx
      (fun l i => (gaussian_direct_twiddles_error P.first k l i).1) j).1
  have hw : w.natAbs.size ≤ 2 * P.first + s + 4 * k + 3 := by
    change (gaussianIntegerDefect P.first s
      (generalFloorOptimizedResourceRun d k s v input).first.values[j.val]).natAbs.size ≤ _
    rw [gaussian_optimized_resource_first_eq, gaussian_short_shift_reencode_eq, gaussian_shift_reencode_eq]
    dsimp only [generalFloorIntegerSamples]
    rw [← gaussian_shared_positive_fft_eq]
    exact gaussian_family_defect_bits gaussianDirectTwiddles gaussian_direct_family_accurate
      d k s P.first input hP j _ (by simp [gaussianDefectWork, P])
  have hnat : u ≤ w.natAbs := by
    have h := Int.toNat_add_toNat_neg_eq_natAbs w
    dsimp only [u]
    omega
  have hU : u.size ≤ 128 * A :=
    ((Nat.size_le_size hnat).trans hw).trans (by dsimp only [A] at henv ⊢; omega)
  have hlen := gaussian_log_cutoff_le e u P.log (128 * A) hU
  change n ≤ P.log + 4 + (128 * A + e + 1).size at hlen
  have hsize : (128 * A + e + 1).size ≤ 128 * A + e + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hn : n ≤ 512 * A := by dsimp only [e, A] at henv hlen hsize ⊢; omega
  have hword : gaussianIntegerLogBits e u P.log ≤ W := by
    let C := n + 2
    have hcsize : C.size ≤ C := Nat.size_le.mpr Nat.lt_two_pow_self
    have hesize : (u.size + e + 1).size ≤ u.size + e + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have hC : C ≤ 514 * A := by dsimp only [C, A] at ⊢ hn; omega
    have hleft : u.size + C.size + 3 ≤ 645 * A := by dsimp only [A] at ⊢ hU hC; omega
    have hright : C.size + 4 ≤ 518 * A := by dsimp only [A] at ⊢ hC; omega
    have hlinear : P.log + (u.size + e + 1).size + u.size + 4 ≤ 512 * A := by
      dsimp only [e, A] at henv hesize hU ⊢
      omega
    have hm1 := Nat.mul_le_mul hC hleft
    have hm2 := Nat.mul_le_mul hC hright
    have hsq : A ≤ A ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ A by dsimp [A]; omega) (by decide : 1 ≤ 2)
    change C * (u.size + C.size + 3) + C * (C.size + 4) +
      P.log + (u.size + e + 1).size + u.size + 4 ≤ W
    dsimp only [W]
    nlinarith only [hm1, hm2, hlinear, hsq]
  have hterms : r.logs[j.val].terms = n := by
    dsimp only [r, generalFloorOptimizedResourceRun]
    simp only [Vector.getElem_map, gaussian_counted_integer_log_correct]
    rfl
  have hwork := gaussian_integer_log_work_bits e u P.log
  change 0 < u ∧ u.size ≤ 128 * A ∧ r.logs[j.val].terms ≤ 512 * A ∧
    GaussianLogWorkBounded e u P.log W
  refine ⟨by dsimp only [u]; omega, hU, hterms ▸ hn, ?_⟩
  exact ⟨fun i hi z hz => (hwork.1 i hi z hz).trans hword,
    fun i hi z hz => (hwork.2.1 i hi z hz).trans hword,
    fun z hz => (hwork.2.2 z hz).trans hword⟩

private theorem optimized_phase_work_mono (b level j L W : ℕ) (hLW : L ≤ W)
    (h : GaussianDirectPhaseWorkBounded b level j L) : GaussianDirectPhaseWorkBounded b level j W := by
  dsimp only [GaussianDirectPhaseWorkBounded] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨fun i hi z hz => (h1 i hi z hz).trans hLW,
    fun i hi z hz => (h2 i hi z hz).trans hLW, fun z hz => (h3 z hz).trans hLW,
    fun z hz => (h4 z hz).trans hLW, fun i hi z hz => (h5 i hi z hz).trans hLW,
    fun i hi z hz => (h6 i hi z hz).trans hLW, fun z hz => (h7 z hz).trans hLW,
    fun z hz => (h8 z hz).trans hLW, fun z hz => (h9 z hz).trans hLW⟩

private theorem optimized_table_work_mono (b k L W : ℕ) (hLW : L ≤ W)
    (h : GaussianDirectTableWorkBounded b k L) : GaussianDirectTableWorkBounded b k W :=
  ⟨fun i hi z hz => (h.1 i hi z hz).trans hLW,
    fun i hi z hz => (h.2.1 i hi z hz).trans hLW,
    fun z hz => (h.2.2.1 z hz).trans hLW,
    fun l j => optimized_phase_work_mono _ _ _ _ _ hLW (h.2.2.2 l j)⟩

/-- G183: this includes each table's shared pi even on the empty-level grid. -/
theorem gaussian_optimized_tables_work (k s v : ℕ) :
    let P := gaussianOptimizedPrecisions k s v
    ∀ b ∈ [P.first, P.log, P.half, P.last],
      GaussianDirectTableWorkBounded b k (512 * (128 * (k + s + v + 16)) ^ 2) := by
  dsimp only
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  intro b hb
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at henv
  change b ∈ [P.first, P.log, P.half, P.last] at hb
  have hbA : b ≤ 32 * A := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> omega
  have hsmall : b + k + 80 ≤ 128 * A := by dsimp only [A] at hbA ⊢; omega
  apply optimized_table_work_mono b k _ _ ?_ (gaussian_direct_table_work_bits b k)
  exact Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hsmall 2)

private theorem optimized_four_fft_work_mono (d k s v : ℕ) (input : GaussianDyadicInput d)
    (L W : ℕ) (hLW : L ≤ W) (h : GaussianOptimizedFourFFTWorkBounded d k s v input L) :
    GaussianOptimizedFourFFTWorkBounded d k s v input W := by
  dsimp only [GaussianOptimizedFourFFTWorkBounded] at h ⊢
  have hp := Nat.sub_le_sub_right (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hLW) 1
  exact ⟨gaussian_fft_integer_bound_mono _ _ _ _ _ _ hp h.1,
    gaussian_fft_integer_bound_mono _ _ _ _ _ _ hp h.2.1,
    gaussian_fft_integer_bound_mono _ _ _ _ _ _ hp h.2.2.1,
    gaussian_fft_integer_bound_mono _ _ _ _ _ _ hp h.2.2.2⟩

private theorem optimized_log_work_mono (e u b L W : ℕ) (hLW : L ≤ W)
    (h : GaussianLogWorkBounded e u b L) : GaussianLogWorkBounded e u b W :=
  ⟨fun i hi z hz => (h.1 i hi z hz).trans hLW,
    fun i hi z hz => (h.2.1 i hi z hz).trans hLW,
    fun z hz => (h.2.2 z hz).trans hLW⟩

/-- G184: the complete declared numerical-data scopes and the finite source
have compatible budgets for this same generated optimized execution. -/
theorem gaussian_optimized_numerical_work (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    GaussianOptimizedNumericalWorkBounded d k s v input (65536 * (128 * (k + s + v + 16)) ^ 3) ∧
    GaussianSourceWorkBounded input (gaussianOptimizedPrecisions k s v).first := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let W := 65536 * (128 * A) ^ 3
  let r := generalFloorOptimizedResourceRun d k s v input
  have hbase : 1 ≤ 128 * A := by dsimp only [A]; omega
  have h13 : 128 * A ≤ (128 * A) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase (by decide : 1 ≤ 3)
  have h23 : (128 * A) ^ 2 ≤ (128 * A) ^ 3 := pow_le_pow_right₀ hbase (by decide)
  have hlin : 256 * A ≤ W := by dsimp only [W]; nlinarith only [h13]
  have hquad : 65536 * (128 * A) ^ 2 ≤ W := Nat.mul_le_mul_left 65536 h23
  have htab : 512 * (128 * A) ^ 2 ≤ W :=
    (Nat.mul_le_mul_left 512 h23).trans (Nat.mul_le_mul_right _ (by decide))
  refine ⟨?_, gaussian_source_work_bits d P.first input⟩
  change GaussianOptimizedFourFFTWorkBounded d k s v input W ∧
    (∀ j : Fin (2 ^ k), ∀ z ∈ gaussianDefectWork P.first s r.first.values[j.val], z.natAbs.size ≤ W) ∧
    (∀ j : Fin (2 ^ k), GaussianLogWorkBounded (2 * P.first + s)
      (gaussianIntegerDefect P.first s r.first.values[j.val]).toNat P.log W) ∧
    (∀ j : Fin (2 ^ k), GaussianSplitAllWorkBounded P.half r.third.values[j.val] (s + 2) P.last W) ∧
    (∀ b ∈ [P.first, P.log, P.half, P.last], GaussianDirectTableWorkBounded b k W)
  refine ⟨optimized_four_fft_work_mono d k s v input _ _ hlin
    (gaussian_optimized_four_fft_work d k s v input hfit hP), ?_, ?_, ?_, ?_⟩
  · intro j z hz
    change z ∈ gaussianDefectWork P.first s
      (generalFloorOptimizedResourceRun d k s v input).first.values[j.val] at hz
    rw [gaussian_optimized_resource_first_eq, gaussian_short_shift_reencode_eq, gaussian_shift_reencode_eq] at hz
    dsimp only [generalFloorIntegerSamples] at hz
    rw [← gaussian_shared_positive_fft_eq] at hz
    apply (gaussian_family_defect_bits gaussianDirectTwiddles gaussian_direct_family_accurate
      d k s P.first input hP j z hz).trans
    have henv := gaussian_optimized_precision_envelope k s v
    change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at henv
    have hsmall : 2 * P.first + s + 4 * k + 3 ≤ 256 * A := by dsimp only [A] at henv ⊢; omega
    exact hsmall.trans hlin
  · intro j
    exact optimized_log_work_mono _ _ _ _ _ hquad (gaussian_optimized_log_work d k s v input hfit hP j).2.2.2
  · intro j
    change GaussianSplitAllWorkBounded P.half
      (generalFloorOptimizedResourceRun d k s v input).third.values[j.val] (s + 2) P.last W
    rw [gaussian_optimized_resource_third_eq]
    exact gaussian_optimized_full_split_work d k s v input hfit hP j
  · intro b hb
    exact optimized_table_work_mono b k _ _ htab (gaussian_optimized_tables_work k s v b hb)

/-- Exact counts of one split execution, including restoration squares,
angle/reduction products, precision drops and the separate remainder. -/
theorem gaussian_optimized_split_core_arithmetic (a B b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianOptimizedSplitCore a x B b
    r.arithmetic.multiplications = 8 * (r.realTerms + r.phaseTerms) +
      5 * gaussianExpScale B + 7 * r.piTerms + 42 ∧
    r.arithmetic.additions = 4 * (r.realTerms + r.phaseTerms) +
      2 * gaussianExpScale B + r.piTerms + 13 ∧
    r.arithmetic.divisions = 10 ∧ r.remainders = 1 := by
  have hm := fun a x B b => (gaussian_counted_integer_exp_correct a x B b).2.2.2.1
  have ha := fun a x B b => (gaussian_counted_integer_exp_correct a x B b).2.2.2.2.1
  have hd := fun a x B b => (gaussian_counted_integer_exp_correct a x B b).2.2.2.2.2
  have hs := fun a x B b => (gaussian_counted_integer_exp_correct a x B b).2.2.1
  have hpm := fun k => (gaussian_counted_pi_correct k).2.1
  have hpa := fun k => (gaussian_counted_pi_correct k).2.2.1
  have hpd := fun k => (gaussian_counted_pi_correct k).2.2.2
  have hscale : gaussianExpScale 8 = 5 := by decide
  dsimp only
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp only [gaussianOptimizedSplitCore, gaussianAddArithmetic, hm, hs, hpm, hpa, hscale,
      Nat.add_sub_cancel]
    ring
  · simp only [gaussianOptimizedSplitCore, gaussianAddArithmetic, ha, hs, hpa, hscale,
      Nat.add_sub_cancel]
    ring
  · simp only [gaussianOptimizedSplitCore, gaussianAddArithmetic, hd, hpd]

/-- Four retained transforms have the same shape-based arithmetic identities
at these new precisions, independent of input validity. -/
theorem gaussian_optimized_resource_fft_arithmetic (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let r := generalFloorOptimizedResourceRun d k s v input
    r.fftArithmetic.multiplications = 8 * k * 2 ^ k ∧
    r.fftArithmetic.additions = 12 * k * 2 ^ k ∧
    r.fftArithmetic.divisions = 4 * k * 2 ^ k := by
  have hm := fun D t x => (gaussian_shared_fft_arithmetic D k t x).1
  have ha := fun D t x => (gaussian_shared_fft_arithmetic D k t x).2.1
  have hd := fun D t x => (gaussian_shared_fft_arithmetic D k t x).2.2
  have hpm := fun D t x => (gaussian_shared_positive_arithmetic D k t x).1
  have hpa := fun D t x => (gaussian_shared_positive_arithmetic D k t x).2.1
  have hpd := fun D t x => (gaussian_shared_positive_arithmetic D k t x).2.2
  simp only [generalFloorOptimizedResourceRun, gaussianAddArithmetic, hm, ha, hd, hpm, hpa, hpd]
  constructor
  · ring
  · constructor <;> ring

/-- All four actual direct tables, including their shared Machin executions. -/
theorem gaussian_optimized_resource_table_arithmetic (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let P := gaussianOptimizedPrecisions k s v
    let S := P.first + P.log + P.half + P.last
    let N := 2 ^ k
    let c := (generalFloorOptimizedResourceRun d k s v input).tableArithmetic
    c.multiplications = 14 * S + 412 + (N - 1) * (8 * S + 2620) ∧
    c.additions = 2 * S + 60 + (N - 1) * (4 * S + 1288) ∧
    c.divisions = 20 * (N - 1) := by
  have hm := fun b k => (gaussian_counted_direct_table_correct b k).2.1
  have ha := fun b k => (gaussian_counted_direct_table_correct b k).2.2.1
  have hd := fun b k => (gaussian_counted_direct_table_correct b k).2.2.2
  simp only [generalFloorOptimizedResourceRun, gaussianAddArithmetic, hm, ha, hd]
  constructor
  · ring
  · constructor <;> ring

private theorem optimized_resource_log_bound (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let A := k + s + v + 16
    let r := generalFloorOptimizedResourceRun d k s v input
    r.logArithmetic.multiplications ≤ 6145 * (2 ^ k) * A ∧
    r.logArithmetic.additions ≤ 1025 * (2 ^ k) * A ∧ r.logArithmetic.divisions = 2 ^ k := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let N := 2 ^ k
  let r := generalFloorOptimizedResourceRun d k s v input
  have hA : 16 ≤ A := by dsimp [A]; omega
  have hlog (j : Fin (2 ^ k)) := (gaussian_optimized_log_work d k s v input hfit hP j).2.2.1
  have hlpoint (j : Fin (2 ^ k)) :
      r.logs[j.val].arithmetic.multiplications ≤ 6145 * A ∧
      r.logs[j.val].arithmetic.additions ≤ 1025 * A ∧ r.logs[j.val].arithmetic.divisions = 1 := by
    have hn := hlog j
    change r.logs[j.val].terms ≤ 512 * A at hn
    have he := gaussian_counted_integer_log_correct (2 * P.first + s)
      (gaussianIntegerDefect P.first s r.first.values[j.val]).toNat P.log
    have heq : r.logs[j.val] = gaussianCountedIntegerLog (2 * P.first + s)
        (gaussianIntegerDefect P.first s r.first.values[j.val]).toNat P.log := by
      dsimp only [r, generalFloorOptimizedResourceRun]
      simp only [Vector.getElem_map]
      rfl
    have hm : r.logs[j.val].arithmetic.multiplications = 12 * r.logs[j.val].terms + 5 := by
      rw [heq]; exact he.2.2.1
    have ha : r.logs[j.val].arithmetic.additions = 2 * r.logs[j.val].terms + 2 := by
      rw [heq]; exact he.2.2.2.1
    have hd : r.logs[j.val].arithmetic.divisions = 1 := by
      rw [heq]; exact he.2.2.2.2
    exact ⟨by omega, by omega, hd⟩
  have hlm : r.logArithmetic.multiplications ≤ 6145 * N * A := by
    change (∑ j : Fin (2 ^ k), r.logs[j.val].arithmetic.multiplications) ≤ _
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), 6145 * A := Finset.sum_le_sum (fun j _ => (hlpoint j).1)
      _ = _ := by simp [N, mul_comm, mul_left_comm]
  have hla : r.logArithmetic.additions ≤ 1025 * N * A := by
    change (∑ j : Fin (2 ^ k), r.logs[j.val].arithmetic.additions) ≤ _
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), 1025 * A := Finset.sum_le_sum (fun j _ => (hlpoint j).2.1)
      _ = _ := by simp [N, mul_comm, mul_left_comm]
  have hld : r.logArithmetic.divisions = N := by
    change (∑ j : Fin (2 ^ k), r.logs[j.val].arithmetic.divisions) = _
    simp only [(hlpoint _).2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    rfl
  exact ⟨hlm, hla, hld⟩

private theorem optimized_resource_split_bound (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let A := k + s + v + 16
    let r := generalFloorOptimizedResourceRun d k s v input
    r.splitArithmetic.multiplications ≤ 4096 * (2 ^ k) * A ∧
    r.splitArithmetic.additions ≤ 2048 * (2 ^ k) * A ∧ r.splitArithmetic.divisions = 10 * (2 ^ k) := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let N := 2 ^ k
  let r := generalFloorOptimizedResourceRun d k s v input
  have hA : 16 ≤ A := by dsimp [A]; omega
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at henv
  have hsize : (s + 2).size ≤ s + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hscale : gaussianExpScale (s + 2) ≤ A := by
    have hs : (s + 2 + 1).size ≤ s + 2 + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
    dsimp only [gaussianExpScale, A]
    omega
  have hspoint (j : Fin (2 ^ k)) :
      r.samples[j.val].arithmetic.multiplications ≤ 4096 * A ∧
      r.samples[j.val].arithmetic.additions ≤ 2048 * A ∧ r.samples[j.val].arithmetic.divisions = 10 := by
    have hbits := (gaussian_optimized_half_bits d k s v input hfit hP j).2
    rw [← gaussian_optimized_resource_third_eq d k s v input] at hbits
    change r.third.values[j.val].2.natAbs.size ≤ P.half + k + (s + 2).size + 2 at hbits
    have hy : r.third.values[j.val].2.natAbs.size ≤ 33 * A := by dsimp only [A] at henv ⊢; omega
    have ht := gaussian_split_exp_terms_bound P.half (s + 2) P.last r.third.values[j.val]
    have heq : r.samples[j.val] = gaussianOptimizedSplitCore P.half r.third.values[j.val] (s + 2) P.last := by
      dsimp only [r, generalFloorOptimizedResourceRun]
      simp only [Vector.getElem_map]
      rfl
    have hterms : r.samples[j.val].realTerms + r.samples[j.val].phaseTerms + r.samples[j.val].piTerms =
        (gaussianCountedSplitExp P.half r.third.values[j.val] (s + 2) P.last).realTerms +
          (gaussianCountedSplitExp P.half r.third.values[j.val] (s + 2) P.last).phaseTerms +
          (gaussianCountedSplitExp P.half r.third.values[j.val] (s + 2) P.last).piTerms := by
      rw [heq]; rfl
    dsimp only at ht
    rw [← hterms] at ht
    have hn : r.samples[j.val].realTerms + r.samples[j.val].phaseTerms + r.samples[j.val].piTerms ≤
        222 * A := by
      have hB : s + 2 ≤ A := by dsimp [A]; omega
      omega
    have hc : r.samples[j.val].arithmetic.multiplications =
        8 * (r.samples[j.val].realTerms + r.samples[j.val].phaseTerms) +
          5 * gaussianExpScale (s + 2) + 7 * r.samples[j.val].piTerms + 42 ∧
      r.samples[j.val].arithmetic.additions =
        4 * (r.samples[j.val].realTerms + r.samples[j.val].phaseTerms) +
          2 * gaussianExpScale (s + 2) + r.samples[j.val].piTerms + 13 ∧
      r.samples[j.val].arithmetic.divisions = 10 ∧ r.samples[j.val].remainders = 1 := by
      rw [heq]
      exact gaussian_optimized_split_core_arithmetic P.half (s + 2) P.last r.third.values[j.val]
    exact ⟨by omega, by omega, hc.2.2.1⟩
  have hsm : r.splitArithmetic.multiplications ≤ 4096 * N * A := by
    change (∑ j : Fin (2 ^ k), r.samples[j.val].arithmetic.multiplications) ≤ _
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), 4096 * A := Finset.sum_le_sum (fun j _ => (hspoint j).1)
      _ = _ := by simp [N, mul_comm, mul_left_comm]
  have hsa : r.splitArithmetic.additions ≤ 2048 * N * A := by
    change (∑ j : Fin (2 ^ k), r.samples[j.val].arithmetic.additions) ≤ _
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), 2048 * A := Finset.sum_le_sum (fun j _ => (hspoint j).2.1)
      _ = _ := by simp [N, mul_comm, mul_left_comm]
  have hsd : r.splitArithmetic.divisions = 10 * N := by
    change (∑ j : Fin (2 ^ k), r.samples[j.val].arithmetic.divisions) = _
    simp only [(hspoint _).2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    dsimp only [N]
    ring
  exact ⟨hsm, hsa, hsd⟩

private theorem optimized_resource_table_bound (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let A := k + s + v + 16
    let r := generalFloorOptimizedResourceRun d k s v input
    r.tableArithmetic.multiplications ≤ 4096 * (2 ^ k) * A ∧
    r.tableArithmetic.additions ≤ 2048 * (2 ^ k) * A ∧ r.tableArithmetic.divisions ≤ 20 * (2 ^ k) := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let N := 2 ^ k
  let r := generalFloorOptimizedResourceRun d k s v input
  have hA : 16 ≤ A := by dsimp [A]; omega
  have hN : 1 ≤ N := by dsimp [N]; exact Nat.one_le_two_pow
  have hNA : A ≤ N * A := by nlinarith only [Nat.mul_le_mul_right A hN]
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at henv
  let S := P.first + P.log + P.half + P.last
  have hS : S ≤ 128 * A := by dsimp [S]; omega
  have ht := gaussian_optimized_resource_table_arithmetic d k s v input
  change r.tableArithmetic.multiplications = 14 * S + 412 + (N - 1) * (8 * S + 2620) ∧
    r.tableArithmetic.additions = 2 * S + 60 + (N - 1) * (4 * S + 1288) ∧
    r.tableArithmetic.divisions = 20 * (N - 1) at ht
  have htm : r.tableArithmetic.multiplications ≤ 4096 * N * A := by
    have hp : 14 * S + 412 ≤ 2048 * A := by omega
    have he : 8 * S + 2620 ≤ 2048 * A := by omega
    have hmul := Nat.mul_le_mul (Nat.sub_le N 1) he
    rw [ht.1]
    nlinarith only [hp, hmul, hNA]
  have hta : r.tableArithmetic.additions ≤ 2048 * N * A := by
    have hp : 2 * S + 60 ≤ 512 * A := by omega
    have he : 4 * S + 1288 ≤ 1024 * A := by omega
    have hmul := Nat.mul_le_mul (Nat.sub_le N 1) he
    rw [ht.2.1]
    nlinarith only [hp, hmul, hNA, Nat.zero_le (N * A)]
  have htd : r.tableArithmetic.divisions ≤ 20 * N := by rw [ht.2.2]; omega
  exact ⟨htm, hta, htd⟩

/-- G185: named scalar arithmetic of this same execution is O(N A).
Uncounted program/primitive/access/storage scopes remain separate. -/
theorem gaussian_optimized_resource_core_bound (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let A := k + s + v + 16
    let r := generalFloorOptimizedResourceRun d k s v input
    r.coreArithmetic.multiplications ≤ 16384 * (2 ^ k) * A ∧
    r.coreArithmetic.additions ≤ 8192 * (2 ^ k) * A ∧
    r.coreArithmetic.divisions ≤ 128 * (2 ^ k) * A ∧
    r.phaseRemainders = 2 ^ k := by
  let A := k + s + v + 16
  let N := 2 ^ k
  let r := generalFloorOptimizedResourceRun d k s v input
  have hA : 16 ≤ A := by dsimp [A]; omega
  have hk : k ≤ A := by dsimp [A]; omega
  have hkN : k * N ≤ N * A := by nlinarith only [Nat.mul_le_mul_right N hk]
  have hf := gaussian_optimized_resource_fft_arithmetic d k s v input
  change r.fftArithmetic.multiplications = 8 * k * N ∧
    r.fftArithmetic.additions = 12 * k * N ∧ r.fftArithmetic.divisions = 4 * k * N at hf
  have hfm : r.fftArithmetic.multiplications ≤ 8 * N * A := by rw [hf.1]; nlinarith only [hkN]
  have hfa : r.fftArithmetic.additions ≤ 12 * N * A := by rw [hf.2.1]; nlinarith only [hkN]
  have hfd : r.fftArithmetic.divisions ≤ 4 * N * A := by rw [hf.2.2]; nlinarith only [hkN]
  have hl := optimized_resource_log_bound d k s v input hfit hP
  change r.logArithmetic.multiplications ≤ 6145 * N * A ∧
    r.logArithmetic.additions ≤ 1025 * N * A ∧ r.logArithmetic.divisions = N at hl
  obtain ⟨hlm, hla, hld⟩ := hl
  have hs := optimized_resource_split_bound d k s v input hfit hP
  change r.splitArithmetic.multiplications ≤ 4096 * N * A ∧
    r.splitArithmetic.additions ≤ 2048 * N * A ∧ r.splitArithmetic.divisions = 10 * N at hs
  obtain ⟨hsm, hsa, hsd⟩ := hs
  have ht := optimized_resource_table_bound d k s v input
  change r.tableArithmetic.multiplications ≤ 4096 * N * A ∧
    r.tableArithmetic.additions ≤ 2048 * N * A ∧ r.tableArithmetic.divisions ≤ 20 * N at ht
  obtain ⟨htm, hta, htd⟩ := ht
  have hdiv : N ≤ N * A := by nlinarith only [Nat.mul_le_mul_left N (show 1 ≤ A by omega)]
  change r.coreArithmetic.multiplications ≤ 16384 * N * A ∧
    r.coreArithmetic.additions ≤ 8192 * N * A ∧
    r.coreArithmetic.divisions ≤ 128 * N * A ∧ r.phaseRemainders = N
  refine ⟨?_, ?_, ?_, ?_⟩
  · change r.tableArithmetic.multiplications + (r.fftArithmetic.multiplications +
      (r.logArithmetic.multiplications + r.splitArithmetic.multiplications)) ≤ _
    nlinarith only [htm, hfm, hlm, hsm, Nat.zero_le (N * A)]
  · change r.tableArithmetic.additions + (r.fftArithmetic.additions +
      (r.logArithmetic.additions + r.splitArithmetic.additions)) ≤ _
    nlinarith only [hta, hfa, hla, hsa, Nat.zero_le (N * A)]
  · change r.tableArithmetic.divisions + (r.fftArithmetic.divisions +
      (r.logArithmetic.divisions + r.splitArithmetic.divisions)) ≤ _
    rw [hld, hsd]
    nlinarith only [htd, hfd, hdiv, Nat.zero_le (N * A)]
  · change (∑ j : Fin (2 ^ k), r.samples[j.val].remainders) = N
    have hp (j : Fin (2 ^ k)) : r.samples[j.val].remainders = 1 := by
      dsimp only [r, generalFloorOptimizedResourceRun]
      simp only [Vector.getElem_map]
      rfl
    simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rfl

/-- G186: explicit finite data, one sufficient-grid resource run, original
whole-circle accuracy and its same-run numerical/core certificate. -/
theorem gaussian_optimized_array_resource_certificate (d t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let A := k + s + v + 16
    let r := generalFloorOptimizedArrayResourceRun d t input
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode r.output)
    gaussianArrayMaterialize r.output = gaussianArrayFiniteOutput d t input ∧
    q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    GaussianOptimizedNumericalWorkBounded d k s v (gaussianArrayInput input)
      (65536 * (128 * A) ^ 3) ∧
    GaussianSourceWorkBounded (gaussianArrayInput input) (gaussianOptimizedPrecisions k s v).first ∧
    r.coreArithmetic.multiplications ≤ 16384 * (2 ^ k) * A ∧
    r.coreArithmetic.additions ≤ 8192 * (2 ^ k) * A ∧
    r.coreArithmetic.divisions ≤ 128 * (2 ^ k) * A ∧
    r.phaseRemainders = 2 ^ k := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorOptimizedArrayResourceRun d t input
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
  have hout : r.output = generalFloorOptimizedFiniteOutput d t (gaussianArrayInput input) :=
    gaussian_optimized_resource_output_eq d k s v (gaussianArrayInput input)
  have hcorrect := general_floor_optimized_finite_residual d t (gaussianArrayInput input) hd hP
  rw [← hout] at hcorrect
  have hwork := gaussian_optimized_numerical_work d k s v (gaussianArrayInput input) hfit hP
  have hcore := gaussian_optimized_resource_core_bound d k s v (gaussianArrayInput input) hfit hP
  dsimp only
  refine ⟨?_, hcorrect.1, hcorrect.2.1, hwork.1, hwork.2,
    hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2⟩
  rw [hout]
  rfl

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

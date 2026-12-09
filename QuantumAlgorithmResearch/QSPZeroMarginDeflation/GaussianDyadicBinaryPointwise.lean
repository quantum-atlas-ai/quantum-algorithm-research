import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPointwiseModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryJoined
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Defect and half-bin fees are charged inside their actual producer.
The original circle guarantee follows from exact values; no new error budget
or externally supplied intermediate resource certificate is required. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Exact signed defect; no positivity assumption is needed for this identity. -/
theorem gaussian_binary_defect_core_value (b s : ℕ) (x : GaussianDyadicScalar) :
    (gaussianBinaryDefectCore ((2 : ℤ) ^ s)
      ((2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b)) x).value = gaussianIntegerDefect b s x := by
  simp only [gaussianBinaryDefectCore, gaussianIntegerDefect, (gaussian_signed_mul_certificate _ _).1]

/-- G228: the old actual-data scope supplies every operand needed by the fees. -/
theorem gaussian_binary_defect_certificate (b s : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianBinaryDefectCore ((2 : ℤ) ^ s)
      ((2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b)) x
    r.value = gaussianIntegerDefect b s x ∧
    (∀ W : ℕ, (∀ z ∈ gaussianDefectWork b s x, z.natAbs.size ≤ W) →
      r.charge ≤ 1024 * (W + 1) ^ 2) := by
  refine ⟨gaussian_binary_defect_core_value b s x, ?_⟩
  intro W hw
  have mulfee (u v : ℤ) (hu : u.natAbs.size ≤ W) (hv : v.natAbs.size ≤ W) :
      (gaussianSignedMul u v).charge ≤ 256 * (W + 1) ^ 2 := by
    apply (gaussian_signed_mul_certificate u v).2.2.trans
    have h := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left
      (show u.natAbs.size + v.natAbs.size + 2 ≤ 2 * (W + 1) by omega) 2)
    nlinarith only [h]
  have hx1 := hw x.1 (by simp [gaussianDefectWork])
  have hx2 := hw x.2 (by simp [gaussianDefectWork])
  have hp := hw ((2 : ℤ) ^ s) (by simp [gaussianDefectWork])
  have hsum := hw (x.1 * x.1 + x.2 * x.2) (by simp [gaussianDefectWork])
  have hsq1 := hw (x.1 * x.1) (by simp [gaussianDefectWork])
  have hsq2 := hw (x.2 * x.2) (by simp [gaussianDefectWork])
  have hdc := hw ((2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b)) (by simp [gaussianDefectWork])
  have hscale := hw ((2 : ℤ) ^ s * (x.1 * x.1 + x.2 * x.2)) (by simp [gaussianDefectWork])
  have hout := hw (gaussianIntegerDefect b s x) (by simp [gaussianDefectWork])
  have hfee1 := mulfee x.1 x.1 hx1 hx1
  have hfee2 := mulfee x.2 x.2 hx2 hx2
  have hfee3 := mulfee ((2 : ℤ) ^ s) (x.1 * x.1 + x.2 * x.2) hp hsum
  have hs : W + 1 ≤ (W + 1) ^ 2 := by nlinarith
  dsimp only [gaussianBinaryDefectCore]
  simp only [(gaussian_signed_mul_certificate _ _).1]
  change (gaussianSignedMul x.1 x.1).charge + (gaussianSignedMul x.2 x.2).charge +
    (gaussianSignedMul ((2 : ℤ) ^ s) (x.1 * x.1 + x.2 * x.2)).charge +
    2 * (max (x.1 * x.1).natAbs.size (x.2 * x.2).natAbs.size + 1) +
    2 * (max (((2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b)).natAbs.size)
      (((2 : ℤ) ^ s * (x.1 * x.1 + x.2 * x.2)).natAbs.size) + 1) +
    (gaussianIntegerDefect b s x).natAbs.size + 1 ≤ _
  have hm1 := max_le hsq1 hsq2
  have hm2 := max_le hdc hscale
  nlinarith only [hfee1, hfee2, hfee3, hout, hm1, hm2, hs]

/-- Setup is shared; its fees pay bit-writing powers and the actual DC addition. -/
theorem gaussian_binary_defect_setup_bound (b s : ℕ) :
    (gaussianBinaryDefectSetup b s).charge ≤ 32 * (b + s + 2) := by
  have hb : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hs : s.size ≤ s := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [gaussianBinaryDefectSetup, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl, Nat.size_pow]
  omega

/-- Full Nyquist and DC preserve the exact old half-spectrum vector. -/
theorem gaussian_binary_half_value (k : ℕ) (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianBinaryHalfBins k xs).values = gaussianHalfBins k xs := by
  apply Vector.ext
  intro i hi
  simp only [gaussianBinaryHalfBins, Vector.getElem_map, Vector.getElem_ofFn,
    gaussianBinaryHalfEntry, gaussianHalfBins]
  split_ifs <;> rfl

/-- G229: the charged branch and array accesses use the actual entry words. -/
theorem gaussian_binary_half_certificate (k : ℕ) (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    let r := gaussianBinaryHalfBins k xs
    r.values = gaussianHalfBins k xs ∧
    (∀ W : ℕ, (∀ j : Fin (2 ^ k), GaussianScalarBits xs[j.val] W) →
      r.charge ≤ 32 * 2 ^ k * (W + k + 2)) := by
  refine ⟨gaussian_binary_half_value k xs, ?_⟩
  intro W hw
  have hp (j : Fin (2 ^ k)) :
      (gaussianBinaryHalfEntry k (2 ^ k / 2) j.val xs[j.val]).2 ≤ 16 * (W + k + 2) := by
    have hx := hw j
    dsimp only [GaussianScalarBits] at hx
    dsimp only [gaussianBinaryHalfEntry]
    split_ifs <;> dsimp only <;> omega
  have hsum : (∑ j : Fin (2 ^ k), (gaussianBinaryHalfEntry k (2 ^ k / 2) j.val xs[j.val]).2) ≤
      2 ^ k * (16 * (W + k + 2)) := by
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), 16 * (W + k + 2) := Finset.sum_le_sum (fun j _ => hp j)
      _ = _ := by simp
  have hhead : k + 1 ≤ 2 ^ k * (W + k + 2) := by
    have h := Nat.mul_le_mul_left (W + k + 2) (Nat.one_le_two_pow (n := k))
    nlinarith only [h]
  dsimp only [gaussianBinaryHalfBins]
  simp only [Vector.getElem_ofFn]
  nlinarith only [hsum, hhead]

/-- The charged pointwise implementation changes no field of the four-FFT kernel. -/
theorem gaussian_prepared_pointwise_value (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedPointwiseRun d k s v source).kernel = generalFloorPreparedBinaryRun d k s v source := by
  simp only [generalFloorPreparedPointwiseRun, generalFloorPreparedBinaryRun,
    gaussianBinaryDefectSetup, Vector.map_map, Function.comp_def, gaussian_binary_defect_core_value,
    gaussian_binary_half_value]

/-- In particular, the new execution consumes the same one actual source vector. -/
theorem gaussian_binary_pointwise_kernel_eq (d k s v : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorBinaryPointwiseRun d k s v input).stage.kernel =
      (generalFloorBinaryJoinedRun d k s v input).kernel := by
  dsimp only [generalFloorBinaryPointwiseRun, generalFloorBinaryJoinedRun]
  rw [gaussian_prepared_pointwise_value]

/-- The new fields retain the same first/second values used by prior audits. -/
theorem gaussian_binary_pointwise_point_charge (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    (generalFloorBinaryPointwiseRun d k s v input).stage.pointCharge ≤
      536870912 * 2 ^ k * (k + s + v + 16) ^ 3 := by
  let P := gaussianOptimizedPrecisions k s v
  let T := k + s + v + 16
  let W := 256 * T
  let N := 2 ^ k
  let r := generalFloorBinaryPointwiseRun d k s v input
  let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
  have hkernel : r.stage.kernel = generalFloorBinaryKernelRun d k s v (gaussianArrayInput input) :=
    (gaussian_binary_pointwise_kernel_eq d k s v input).trans
      (gaussian_binary_joined_kernel_eq d k s v input)
  have heq := gaussian_binary_kernel_stages d k s v (gaussianArrayInput input)
  have hfirst : r.stage.kernel.first.run = q.first :=
    (congrArg (fun a : GaussianBinaryKernelRun d k => a.first.run) hkernel).trans heq.1
  have hsecond : r.stage.kernel.second.run = q.second :=
    (congrArg (fun a : GaussianBinaryKernelRun d k => a.second.run) hkernel).trans heq.2.1
  have henv := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * T ∧ P.log ≤ 32 * T ∧ P.half ≤ 32 * T ∧ P.last ≤ 32 * T at henv
  have hT : 16 ≤ T := by dsimp only [T]; omega
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hW : W + 1 ≤ 512 * T := by dsimp only [W]; omega
  have hk : W + k + 2 ≤ 512 * T := by dsimp only [W, T]; omega
  have hT13 : T ≤ T ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ T) (by decide : 1 ≤ 3)
  have hT23 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ (by omega) (by decide)
  have hNT : T ≤ N * T ^ 3 := hT13.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hdef (j : Fin (2 ^ k)) (z : ℤ)
      (hz : z ∈ gaussianDefectWork P.first s r.stage.kernel.first.run.values[j.val]) :
      z.natAbs.size ≤ W := by
    rw [hfirst] at hz
    change z ∈ gaussianDefectWork P.first s
      (generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)).first.values[j.val] at hz
    rw [gaussian_optimized_resource_first_eq, gaussian_short_shift_reencode_eq, gaussian_shift_reencode_eq] at hz
    dsimp only [generalFloorIntegerSamples] at hz
    rw [← gaussian_shared_positive_fft_eq] at hz
    apply (gaussian_family_defect_bits gaussianDirectTwiddles gaussian_direct_family_accurate
      d k s P.first (gaussianArrayInput input) hP j z hz).trans
    dsimp only [W, T] at henv ⊢
    omega
  have hdefee (j : Fin (2 ^ k)) :
      (gaussianBinaryDefectCore ((2 : ℤ) ^ s)
        ((2 : ℤ) ^ (2 * P.first + s) + (2 : ℤ) ^ (2 * P.first))
        r.stage.kernel.first.run.values[j.val]).charge ≤ 1024 * (W + 1) ^ 2 :=
    (gaussian_binary_defect_certificate P.first s r.stage.kernel.first.run.values[j.val]).2 W (hdef j)
  have hdefsum : (∑ j : Fin (2 ^ k), (gaussianBinaryDefectCore ((2 : ℤ) ^ s)
      ((2 : ℤ) ^ (2 * P.first + s) + (2 : ℤ) ^ (2 * P.first))
      r.stage.kernel.first.run.values[j.val]).charge) ≤ 268435456 * N * T ^ 3 := by
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), 1024 * (W + 1) ^ 2 := Finset.sum_le_sum (fun j _ => hdefee j)
      _ = N * (1024 * (W + 1) ^ 2) := by simp [N]
      _ ≤ _ := by
        have hm := Nat.mul_le_mul_left (1024 * N) (Nat.pow_le_pow_left hW 2)
        have hn := Nat.mul_le_mul_left N hT23
        nlinarith only [hm, hn]
  have hdata := (gaussian_optimized_four_fft_work d k s v (gaussianArrayInput input) hfit hP).2.1
  have hsecondbits (j : Fin (2 ^ k)) : GaussianScalarBits r.stage.kernel.second.run.values[j.val] W := by
    rw [hsecond]
    exact gaussian_fft_audit_output_bits ((2 : ℤ) ^ P.log) k W q.logTable.table
      (fun j => q.logs[j.val].value) hdata j
  have hhalf : (gaussianBinaryHalfBins k r.stage.kernel.second.run.values).charge ≤ 16384 * N * T ^ 3 := by
    apply (gaussian_binary_half_certificate k r.stage.kernel.second.run.values).2 W hsecondbits |>.trans
    have hm := Nat.mul_le_mul_left (32 * N) hk
    have hn := Nat.mul_le_mul_left N hT13
    change 32 * N * (W + k + 2) ≤ 16384 * N * T ^ 3
    nlinarith only [hm, hn]
  have hsetup : (gaussianBinaryDefectSetup P.first s).charge ≤ 2048 * N * T ^ 3 := by
    apply (gaussian_binary_defect_setup_bound P.first s).trans
    have hh : 32 * (P.first + s + 2) ≤ 2048 * T := by dsimp only [T] at henv ⊢; omega
    nlinarith only [hh, hNT]
  have hc : r.stage.pointCharge = (gaussianBinaryDefectSetup P.first s).charge +
      (∑ j : Fin (2 ^ k), (gaussianBinaryDefectCore ((2 : ℤ) ^ s)
        ((2 : ℤ) ^ (2 * P.first + s) + (2 : ℤ) ^ (2 * P.first))
        r.stage.kernel.first.run.values[j.val]).charge) +
      (gaussianBinaryHalfBins k r.stage.kernel.second.run.values).charge := by
    dsimp only [r, P, generalFloorBinaryPointwiseRun, generalFloorPreparedPointwiseRun, gaussianBinaryDefectSetup]
    simp only [Vector.getElem_map]
  change r.stage.pointCharge ≤ 536870912 * N * T ^ 3
  rw [hc]
  nlinarith only [hsetup, hdefsum, hhalf, Nat.zero_le (N * T ^ 3)]

/-- All selected fees now arise in one producer, without re-executing a benchmark. -/
theorem gaussian_binary_pointwise_scan_bound (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    (generalFloorBinaryPointwiseRun d k s v input).charge ≤ 68719476736 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 3) := by
  let r := generalFloorBinaryPointwiseRun d k s v input
  let j := generalFloorBinaryJoinedRun d k s v input
  have hp := gaussian_binary_pointwise_point_charge d k s v input hfit hP
  have hj := (gaussian_binary_joined_certificate d k s v input hfit hP).2.2
  have he : r.charge = j.charge + r.stage.pointCharge := by
    change r.source.charge + r.stage.kernel.fftCharge + r.stage.pointCharge = _
    rw [gaussian_binary_pointwise_kernel_eq]
    rfl
  change r.charge ≤ _
  rw [he]
  nlinarith only [hp, hj, Nat.zero_le ((gaussianArrayPayload input) ^ 2),
    Nat.zero_le (2 ^ k * (k + s + v + 16) ^ 3)]

theorem gaussian_binary_pointwise_finite_output_eq (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorBinaryPointwiseFiniteRun d t input).output = gaussianArrayFiniteOutput d t input := by
  dsimp only [generalFloorBinaryPointwiseFiniteRun]
  rw [gaussian_binary_pointwise_kernel_eq]
  exact gaussian_binary_joined_finite_output_eq d t input

/-- G230: original full-circle correctness and the joined selected scan budget. -/
theorem gaussian_binary_pointwise_finite_certificate (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorBinaryPointwiseFiniteRun d t input
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.output))
    r.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    r.sourceCharge + r.fftCharge + r.pointCharge ≤ 68719476736 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 3) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
  have hout := gaussian_array_finite_residual d t input hd hP
  have hfee := gaussian_binary_pointwise_scan_bound d k s v input hfit hP
  dsimp only
  refine ⟨gaussian_binary_pointwise_finite_output_eq d t input, ?_, ?_, hfee⟩
  · rw [gaussian_binary_pointwise_finite_output_eq]; exact hout.2.1
  · rw [gaussian_binary_pointwise_finite_output_eq]; exact hout.2.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

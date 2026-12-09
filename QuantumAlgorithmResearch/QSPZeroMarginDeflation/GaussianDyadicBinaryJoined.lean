import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryJoinedModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPipeline
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinarySource
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! The actual source and four FFT fees belong to a single finite execution.
All error transport reuses exact value equality, not a second producer call.
The resulting resource theorem has the explicitly selected scan scope only. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- G224: explicit prepared data retain all old kernel fields. -/
theorem gaussian_prepared_binary_run_eq (d k s v : ℕ) (input : GaussianDyadicInput d) :
    generalFloorPreparedBinaryRun d k s v
      (Vector.ofFn (gaussianShortShiftReencode input (gaussianOptimizedPrecisions k s v).first)) =
        generalFloorBinaryKernelRun d k s v input := by
  simp only [generalFloorPreparedBinaryRun, generalFloorBinaryKernelRun, Vector.getElem_ofFn]

/-- The producer reads the vector returned by the one actual source call. -/
theorem gaussian_binary_joined_kernel_eq (d k s v : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorBinaryJoinedRun d k s v input).kernel =
      generalFloorBinaryKernelRun d k s v (gaussianArrayInput input) := by
  dsimp only [generalFloorBinaryJoinedRun]
  rw [gaussian_binary_source_array_value, gaussian_prepared_binary_run_eq]

/-- G225: encoded source and FFT arithmetic budgets now compose on real values. -/
theorem gaussian_binary_joined_certificate (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let r := generalFloorBinaryJoinedRun d k s v input
    r.kernel = generalFloorBinaryKernelRun d k s v (gaussianArrayInput input) ∧
    r.charge = r.source.charge + r.kernel.fftCharge ∧
    r.charge ≤ 17179869184 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 3) := by
  let r := generalFloorBinaryJoinedRun d k s v input
  let L := gaussianArrayPayload input
  let T := k + s + v + 16
  let N := 2 ^ k
  let b := (gaussianOptimizedPrecisions k s v).first
  have hkernel := gaussian_binary_joined_kernel_eq d k s v input
  have hfft := (gaussian_binary_kernel_certificate d k s v (gaussianArrayInput input) hfit hP).2
  have hsource := (gaussian_binary_source_array_certificate d b input).2
  have hb : b ≤ 32 * T := (gaussian_optimized_precision_envelope k s v).1
  have hT : 16 ≤ T := by dsimp only [T]; omega
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hshift : b + 8 ≤ 33 * T := by omega
  have hss : r.source.charge ≤ 16384 * L ^ 2 + 17842176 * T ^ 2 := by
    apply hsource.trans
    have hsquare := Nat.pow_le_pow_left
      (show L + b + 8 ≤ L + 33 * T by omega) 2
    have hnonneg : 0 ≤ ((L : ℤ) - 33 * (T : ℤ)) ^ 2 := sq_nonneg _
    have hnat : (L + 33 * T) ^ 2 ≤ 2 * L ^ 2 + 2178 * T ^ 2 := by
      exact_mod_cast (show ((L : ℤ) + 33 * T) ^ 2 ≤ 2 * (L : ℤ) ^ 2 + 2178 * (T : ℤ) ^ 2 by
        nlinarith only [hnonneg])
    nlinarith only [hsquare, hnat]
  have hff : r.kernel.fftCharge ≤ 4294967296 * N * T ^ 3 := by
    rw [hkernel]
    exact hfft
  have hT23 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ (by omega) (by decide : 2 ≤ 3)
  have hNT : T ^ 3 ≤ N * T ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  have hquad : T ^ 2 ≤ N * T ^ 3 := hT23.trans hNT
  refine ⟨hkernel, rfl, ?_⟩
  change r.source.charge + r.kernel.fftCharge ≤ 17179869184 * (L ^ 2 + N * T ^ 3)
  nlinarith only [hss, hff, hquad, Nat.zero_le (L ^ 2), Nat.zero_le (N * T ^ 3)]

/-- The public result only stores the materialized coefficients and scalar fees. -/
theorem gaussian_binary_joined_finite_output_eq (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorBinaryJoinedFiniteRun d t input).output = gaussianArrayFiniteOutput d t input := by
  dsimp only [generalFloorBinaryJoinedFiniteRun]
  rw [gaussian_binary_joined_kernel_eq]
  exact gaussian_binary_array_eq d t input

/-- G226: internally generated parameters and original-input whole-circle output. -/
theorem gaussian_binary_joined_finite_certificate (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorBinaryJoinedFiniteRun d t input
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.output))
    r.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    gaussianArrayPayload r.output ≤ r.output.precision.size + (d + 1) * (2 * r.output.precision + 6) ∧
    r.sourceCharge + r.fftCharge ≤ 17179869184 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 3) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
  have hout := gaussian_array_finite_residual d t input hd hP
  have hpayload := (gaussian_array_output_payload d t input hd hP).2
  have hfee := (gaussian_binary_joined_certificate d k s v input hfit hP).2.2
  dsimp only
  refine ⟨gaussian_binary_joined_finite_output_eq d t input, ?_, ?_, ?_, hfee⟩
  · rw [gaussian_binary_joined_finite_output_eq]; exact hout.2.1
  · rw [gaussian_binary_joined_finite_output_eq]; exact hout.2.2
  · rw [gaussian_binary_joined_finite_output_eq]; exact hpayload

/-- A parameter bound, not a fee for executing parameter generation. -/
theorem gaussian_joined_parameter_bound (d t : ℕ) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    k + s + v + 16 ≤ 8 * (t + (d + 1).size + 16) := by
  have hs : (3 * (d + 1).size + (t + 5) + 4).size ≤ 3 * (d + 1).size + (t + 5) + 4 :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  have hh := Nat.div_le_self (t + 5 + 1) 2
  dsimp only [gaussianSqrtGrid]
  omega

/-- G227: degree/tolerance/encoded-input form of the same selected scan fee. -/
theorem gaussian_binary_joined_public_bound (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let r := generalFloorBinaryJoinedFiniteRun d t input
    r.sourceCharge + r.fftCharge ≤ 18446744073709551616 *
      ((gaussianArrayPayload input) ^ 2 + (d + 1) ^ 2 * (3 * (d + 1).size + t + 9) *
        2 ^ ((t + 6) / 2) * (t + (d + 1).size + 16) ^ 3) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let L := gaussianArrayPayload input
  let S := t + (d + 1).size + 16
  let T := k + s + v + 16
  let B := (d + 1) ^ 2 * (3 * (d + 1).size + t + 9) * 2 ^ ((t + 6) / 2)
  have ht : T ≤ 8 * S := gaussian_joined_parameter_bound d t
  have hn : 2 ^ k ≤ 2097152 * B := by
    simpa only [k, s, B, Nat.add_assoc, Nat.mul_assoc] using (gaussian_sqrt_grid_size d (t + 5)).2.2
  have hcube : T ^ 3 ≤ 512 * S ^ 3 := by
    have h := Nat.pow_le_pow_left ht 3
    nlinarith only [h]
  have hprod := Nat.mul_le_mul hn hcube
  have hfee := (gaussian_binary_joined_finite_certificate d t input hd hP).2.2.2.2
  change (generalFloorBinaryJoinedFiniteRun d t input).sourceCharge +
      (generalFloorBinaryJoinedFiniteRun d t input).fftCharge ≤ 17179869184 * (L ^ 2 + 2 ^ k * T ^ 3) at hfee
  apply hfee.trans
  change 17179869184 * (L ^ 2 + 2 ^ k * T ^ 3) ≤ 18446744073709551616 * (L ^ 2 + B * S ^ 3)
  nlinarith only [hprod, Nat.zero_le (L ^ 2)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryOutputModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPointwise
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! A direct fourth-vector output copy is paid in the same selected scan
scope as the actual source, four FFTs and two pointwise stages. The independent
unpaid numerical/driver scopes and peak-space questions are still explicit. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- G231: the padded reads are all legal, so no fallback or coefficient closure runs. -/
theorem gaussian_binary_extract_certificate (d k E : ℕ) (xs : Vector GaussianDyadicScalar (2 ^ k))
    (hfit : d + 1 ≤ 2 ^ k) :
    let r := gaussianBinaryExtract d k E xs
    r.output = gaussianArrayMaterialize (⟨E,
      fun i => xs[(Fin.ofNat (2 ^ k) i.val).val].1,
      fun i => xs[(Fin.ofNat (2 ^ k) i.val).val].2⟩ : GaussianDyadicInput d) ∧
    (∀ W : ℕ, (∀ j : Fin (2 ^ k), GaussianScalarBits xs[j.val] W) →
      r.charge ≤ 64 * (d + 1) * (W + k + E.size + (d + 1).size + 4)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [gaussianBinaryExtract, gaussianArrayMaterialize]
    congr 1
    apply Vector.ext
    intro i hi
    have hj : i < 2 ^ k := lt_of_lt_of_le hi hfit
    simp [Vector.getElem_ofFn, gaussianBinaryOutputEntry, hj, Nat.mod_eq_of_lt hj]
  · intro W hw
    let S := W + k + E.size + (d + 1).size + 4
    have hp (j : Fin (d + 1)) :
        (gaussianBinaryOutputEntry k j.val xs).2 ≤ 16 * S := by
      have hj : j.val < 2 ^ k := lt_of_lt_of_le j.isLt hfit
      have hs : j.val.size ≤ k := Nat.size_le.mpr hj
      have hx := hw ⟨j.val, hj⟩
      dsimp only [GaussianScalarBits] at hx
      simp only [gaussianBinaryOutputEntry, dif_pos hj]
      dsimp only [S]
      omega
    have hsum : (∑ j : Fin (d + 1), (gaussianBinaryOutputEntry k j.val xs).2) ≤
        (d + 1) * (16 * S) := by
      calc
        _ ≤ ∑ _j : Fin (d + 1), 16 * S := Finset.sum_le_sum (fun j _ => hp j)
        _ = _ := by simp
    have hhead : E.size + (d + 1).size + k + 4 ≤ S := by dsimp only [S]; omega
    have hmult : S ≤ (d + 1) * S := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [gaussianBinaryExtract]
    simp only [Vector.getElem_ofFn]
    change E.size + (d + 1).size + k + 4 +
      (∑ j : Fin (d + 1), (gaussianBinaryOutputEntry k j.val xs).2) ≤ 64 * (d + 1) * S
    nlinarith only [hsum, hhead, hmult]

/-- No reference producer is called; this is an equality of the observed values. -/
theorem gaussian_binary_output_finite_eq (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d) :
    (generalFloorBinaryOutputFiniteRun d t input).output = gaussianArrayFiniteOutput d t input := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let r := generalFloorBinaryPointwiseRun d k s v input
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
  have hex := (gaussian_binary_extract_certificate d k (P.last + k) r.stage.kernel.fourth.run.values hfit).1
  change (gaussianBinaryExtract d k (P.last + k) r.stage.kernel.fourth.run.values).output = _
  rw [hex]
  exact gaussian_binary_pointwise_finite_output_eq d t input

/-- Output copies use the actual fourth-FFT word bound, not a caller's certificate. -/
theorem gaussian_binary_output_copy_bound (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorBinaryOutputFiniteRun d t input).outputCharge ≤
      32768 * 2 ^ k * (k + s + v + 16) ^ 3 := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let T := k + s + v + 16
  let W := 256 * T
  let r := generalFloorBinaryPointwiseRun d k s v input
  let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
  have heq := gaussian_binary_kernel_stages d k s v (gaussianArrayInput input)
  have hkern : r.stage.kernel = generalFloorBinaryKernelRun d k s v (gaussianArrayInput input) :=
    (gaussian_binary_pointwise_kernel_eq d k s v input).trans (gaussian_binary_joined_kernel_eq d k s v input)
  have hfourth : r.stage.kernel.fourth.run = q.fourth :=
    (congrArg (fun a : GaussianBinaryKernelRun d k => a.fourth.run) hkern).trans heq.2.2.2.1
  have hdata := (gaussian_optimized_four_fft_work d k s v (gaussianArrayInput input) hfit hP).2.2.2
  have hwords (j : Fin (2 ^ k)) : GaussianScalarBits r.stage.kernel.fourth.run.values[j.val] W := by
    rw [hfourth]
    exact gaussian_fft_audit_output_bits ((2 : ℤ) ^ P.last) k W q.lastTable.table
      (fun j => q.samples[j.val].value) hdata j
  have hfee := (gaussian_binary_extract_certificate d k (P.last + k) r.stage.kernel.fourth.run.values hfit).2 W hwords
  have hT : 16 ≤ T := by dsimp only [T]; omega
  have henv : P.last ≤ 32 * T := (gaussian_optimized_precision_envelope k s v).2.2.2
  have he : (P.last + k).size ≤ P.last + k := Nat.size_le.mpr Nat.lt_two_pow_self
  have hdsize : (d + 1).size ≤ k + 1 := by simpa only [Nat.size_pow] using Nat.size_le_size hfit
  have hsmall : W + k + (P.last + k).size + (d + 1).size + 4 ≤ 512 * T := by
    dsimp only [W, T] at henv ⊢
    omega
  have hprod := Nat.mul_le_mul hfit hsmall
  have ht13 : T ≤ T ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ T) (by decide : 1 ≤ 3)
  have hnt := Nat.mul_le_mul_left (2 ^ k) ht13
  apply hfee.trans
  change 64 * (d + 1) * (W + k + (P.last + k).size + (d + 1).size + 4) ≤ 32768 * 2 ^ k * T ^ 3
  nlinarith only [hprod, hnt]

/-- G232: the actual returned array now also pays its own extraction scans. -/
theorem gaussian_binary_output_finite_certificate (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorBinaryOutputFiniteRun d t input
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.output))
    r.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    r.sourceCharge + r.fftCharge + r.pointCharge + r.outputCharge ≤ 137438953472 *
      ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 3) := by
  have heq := gaussian_binary_output_finite_eq d t input hd
  have hout := gaussian_array_finite_residual d t input hd hP
  have hfee := (gaussian_binary_pointwise_finite_certificate d t input hd hP).2.2.2
  have hcopy := gaussian_binary_output_copy_bound d t input hd hP
  dsimp only
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [heq]; exact hout.2.1
  · rw [heq]; exact hout.2.2
  · have hvalues :
        (generalFloorBinaryOutputFiniteRun d t input).sourceCharge +
        (generalFloorBinaryOutputFiniteRun d t input).fftCharge +
        (generalFloorBinaryOutputFiniteRun d t input).pointCharge =
        (generalFloorBinaryPointwiseFiniteRun d t input).sourceCharge +
        (generalFloorBinaryPointwiseFiniteRun d t input).fftCharge +
        (generalFloorBinaryPointwiseFiniteRun d t input).pointCharge := rfl
    rw [hvalues]
    nlinarith only [hfee, hcopy, Nat.zero_le ((gaussianArrayPayload input) ^ 2)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicOptimizedLogScans
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPNoReclaimOptimizedLogScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

-- G190: literal complete frozen type, including all six data/counter fields.
example : ∀ (A D n : ℕ),
  (gaussianScanLogLoop A D n).value = gaussianLogIntegerRun A D n :=
  gaussian_scan_log_loop_value
#print axioms gaussian_scan_log_loop_value

-- G191: literal complete frozen type; the work premise includes both endpoints.
example : ∀ (A D n W : ℕ),
  (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork A D i, z.size ≤ W) →
  (gaussianScanLogLoop A D n).charge ≤ 8192 * (n + 1) * (W + 8) ^ 2 :=
  gaussian_scan_log_loop_charge
#print axioms gaussian_scan_log_loop_charge

-- The complete G192 type retains value erasure and the entire scalar scan fee.
example : ∀ (e u b : ℕ),
    let r := gaussianScanIntegerLog e u b
    r.value = gaussianCountedIntegerLog e u b ∧
    (∀ W : ℕ, GaussianLogWorkBounded e u b W →
      r.charge ≤ 131072 * (gaussianLogTerms e u (b + 2) + 1) * (W + 16) ^ 2) :=
  gaussian_scan_integer_log_certificate
#print axioms gaussian_scan_integer_log_certificate

-- The old value-only interface is retained for downstream consumers.
example : ∀ (e u b : ℕ),
  (gaussianScanIntegerLog e u b).value = gaussianCountedIntegerLog e u b :=
  gaussian_scan_integer_log_value
#print axioms gaussian_scan_integer_log_value

-- The same scalar log returned by the interpreter, consumed without supplying
-- any intermediate state or arithmetic counter certificate.
example (e u b : ℕ) :
    (gaussianScanIntegerLog e u b).value.value = gaussianIntegerDyadicLog e u b := by
  rw [gaussian_scan_integer_log_value]
  rfl

-- The generic loop bridge also covers the zero denominator/empty-loop boundary.
example (A n : ℕ) :
    (gaussianScanLogLoop A 0 n).value = gaussianLogIntegerRun A 0 n :=
  gaussian_scan_log_loop_value A 0 n
example (A D : ℕ) : (gaussianScanLogLoop A D 0).value.numerator = 0 := rfl

-- Total signed division remains the original Euclidean quotient even for D=0.
example (x : ℤ) (D : ℕ) : (gaussianScanIntDiv x D).value = x / (D : ℤ) :=
  gaussian_scan_int_div_value x D
#print axioms gaussian_scan_int_div_value
example (x y : ℤ) :
    (gaussianScanIntMul x y).charge ≤ 128 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 :=
  gaussian_scan_int_mul_charge x y
#print axioms gaussian_scan_int_mul_charge

-- G193: original-input validity, not intermediate accuracy/word certificates.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
    d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let P := gaussianOptimizedPrecisions k s v
    let A := k + s + v + 16
    let q := generalFloorOptimizedResourceRun d k s v input
    let us := q.first.values.map (fun z => (gaussianIntegerDefect P.first s z).toNat)
    let r := gaussianScanLogArray (2 * P.first + s) P.log us
    r.values = q.logs.map (fun z => z.value) ∧
    r.charge ≤ 4951760157141521099596496896 * (2 ^ k) * A ^ 5 :=
  gaussian_scan_log_array_certificate
#print axioms gaussian_scan_log_array_certificate

-- The computable word budget discharges G192 without an external work witness.
-- In particular, no positivity hypothesis is added to its total-value semantics.
example (e u b : ℕ) :
    (gaussianScanIntegerLog e u b).charge ≤
      131072 * (gaussianLogTerms e u (b + 2) + 1) * (gaussianIntegerLogBits e u b + 16) ^ 2 :=
  (gaussian_scan_integer_log_certificate e u b).2 _ (gaussian_integer_log_work_bits e u b)

private def saturated : GaussianDyadicInput 1 := ⟨1, ![1, 0], ![0, 1]⟩
private theorem saturated_eval (z : ℂ) :
    (generalFloorInput (gaussianDyadicDecode saturated)).eval z = (1 + Complex.I * z) / 2 := by
  apply Complex.ext <;>
    norm_num [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
      Fin.sum_univ_succ, gaussianDyadicDecode, saturated, Complex.mul_re, Complex.mul_im] <;> ring
private theorem saturated_circle (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode saturated)).eval z‖ ≤ 1 := by
  rw [saturated_eval, norm_div, Complex.norm_ofNat]
  have h := norm_add_le (1 : ℂ) (Complex.I * z)
  simp only [norm_mul, norm_one, Complex.norm_I, hz, mul_one] at h
  apply (div_le_one (by norm_num)).mpr
  linarith
example : ‖(generalFloorInput (gaussianDyadicDecode saturated)).eval (-Complex.I)‖ = 1 := by
  rw [saturated_eval]
  norm_num

-- A genuinely non-real saturated input, without an external log/word witness.
example :
    let P := gaussianOptimizedPrecisions 1 0 0
    let q := generalFloorOptimizedResourceRun 1 1 0 0 saturated
    let us := q.first.values.map (fun z => (gaussianIntegerDefect P.first 0 z).toNat)
    let r := gaussianScanLogArray (2 * P.first + 0) P.log us
    r.values = q.logs.map (fun z => z.value) ∧
    r.charge ≤ 4951760157141521099596496896 * 2 * 17 ^ 5 :=
  gaussian_scan_log_array_certificate 1 1 0 0 saturated (by decide) saturated_circle

private def constantOne : GaussianDyadicInput 0 := ⟨0, fun _ => 1, fun _ => 0⟩
private theorem constantOne_circle (z : ℂ) (_hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode constantOne)).eval z‖ ≤ 1 := by
  norm_num [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    Fin.sum_univ_succ, gaussianDyadicDecode, constantOne]
  change ‖(1 : ℂ)‖ ≤ 1
  norm_num

-- k=0 remains a one-point FFT/log consumer, including completely saturated P=1.
example :
    let P := gaussianOptimizedPrecisions 0 0 0
    let q := generalFloorOptimizedResourceRun 0 0 0 0 constantOne
    let us := q.first.values.map (fun z => (gaussianIntegerDefect P.first 0 z).toNat)
    let r := gaussianScanLogArray (2 * P.first + 0) P.log us
    r.values = q.logs.map (fun z => z.value) ∧
    r.charge ≤ 4951760157141521099596496896 * 1 * 16 ^ 5 :=
  gaussian_scan_log_array_certificate 0 0 0 0 constantOne (by decide) constantOne_circle

-- Empty arrays still pay their header; this is not the k=0 FFT case above.
example : (gaussianScanLogArray 0 0 (#v[] : Vector ℕ 0)).charge = 8 := by
  simp [gaussianScanLogArray]

end Qatlib.Tests.QSPNoReclaimOptimizedLogScanRegression

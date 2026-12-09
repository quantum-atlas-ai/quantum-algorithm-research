import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedLogScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPOptimizedLogScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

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

-- Complete record erasure remains available independently of its fee certificate.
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

-- G192: literal complete original type, with no positivity or extra word premise.
example : ∀ (e u b : ℕ),
  let r := gaussianScanIntegerLog e u b
  r.value = gaussianCountedIntegerLog e u b ∧
  (∀ W : ℕ, GaussianLogWorkBounded e u b W →
    r.charge ≤ 131072 * (gaussianLogTerms e u (b + 2) + 1) * (W + 16) ^ 2) :=
  gaussian_scan_integer_log_certificate
#print axioms gaussian_scan_integer_log_certificate

-- G193: literal complete original type. All local word bounds come from
-- the input polynomial; no first-FFT/log output certificate is supplied.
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
  gaussian_optimized_log_array_certificate
#print axioms gaussian_optimized_log_array_certificate

-- The array theorem includes the empty-array header, rather than silently
-- dropping it with the empty sum of scalar fees.
example (e b : ℕ) (us : Vector ℕ 0) :
    (gaussianScanLogArray e b us).charge = e.size + b.size + 8 := by
  simp [gaussianScanLogArray]
example (e b T W : ℕ) (us : Vector ℕ 0) (he : e.size ≤ W) (hb : b.size ≤ W) :
    (gaussianScanLogArray e b us).charge ≤ 262144 * (0 + 1) * (T + 1) * (W + 16) ^ 2 :=
  gaussian_scan_log_array_charge e b 0 T W us he hb (by simp) (fun j => Fin.elim0 j)
#print axioms gaussian_scan_log_array_charge

-- A concrete negative logarithm exercises signed final division, while
-- log(1) keeps exact cancellation at zero working/output precision.
example : (gaussianScanIntegerLog 1 1 2).value.value.1 < 0 := by
  rw [gaussian_scan_integer_log_value]
  decide
example : (gaussianScanIntegerLog 0 1 0).value.value = (0, 0) := by
  rw [gaussian_scan_integer_log_value]
  decide

end Qatlib.Tests.QSPOptimizedLogScanRegression

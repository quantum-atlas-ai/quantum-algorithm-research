import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPPiScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G264: complete literal frozen type.
example : ∀ (D n : ℕ),
  (gaussianScanAtanLoop D n).value = gaussianAtanIntegerRun D n :=
  gaussian_scan_atan_loop_value
#print axioms gaussian_scan_atan_loop_value

-- G265: complete literal frozen type, including empty-loop input reads.
example : ∀ (D n W : ℕ),
  D.size ≤ W →
  (∀ i : ℕ, i < n → ∀ z ∈ gaussianAtanIntegerWork D i, z.natAbs.size ≤ W) →
  (gaussianScanAtanLoop D n).charge ≤ 65536 * (n + 1) * (W + 16) ^ 2 :=
  gaussian_scan_atan_loop_charge
#print axioms gaussian_scan_atan_loop_charge

-- G266: complete scalar record, with no caller-side word or accuracy premise.
example : ∀ (k : ℕ),
  let r := gaussianScanPi k
  r.value = gaussianCountedPi k ∧ r.charge ≤ (2 : ℕ) ^ 30 * (k + 8) ^ 5 :=
  gaussian_scan_pi_certificate
#print axioms gaussian_scan_pi_certificate

-- Degenerate denominator and empty loop remain total, with input read fees.
example (n : ℕ) : (gaussianScanAtanLoop 0 n).value = gaussianAtanIntegerRun 0 n :=
  gaussian_scan_atan_loop_value 0 n
example (D : ℕ) : (gaussianScanAtanLoop D 0).charge = D.size + 8 := rfl

-- The second arctan term has the negative sign; all production counters survive.
example : (gaussianScanAtanLoop 1 2).value.numerator = 2 := by
  rw [gaussian_scan_atan_loop_value]; rfl
example : (gaussianScanAtanLoop 1 2).value.sign = 1 := by
  rw [gaussian_scan_atan_loop_value]; rfl
example : (gaussianScanAtanLoop 1 2).value.multiplications = 14 := by
  rw [gaussian_scan_atan_loop_value]; rfl
example : (gaussianScanPi 0).value.arithmetic.multiplications = 47 := by
  rw [gaussian_scan_pi_value]; rfl
example : (gaussianScanPi 0).value.arithmetic.divisions = 0 := rfl

-- Same paid loops supply the final value and every charged contribution.
example (k : ℕ) :
    let n := gaussianScanNatAdd k 3
    let a := gaussianScanAtanLoop 5 n.value
    let c := gaussianScanAtanLoop 239 n.value
    let out := gaussianScanPiFinish k a.value c.value
    (gaussianScanPi k).value = out.value ∧
      (gaussianScanPi k).charge = n.charge + a.charge + c.charge + out.charge := ⟨rfl, rfl⟩

end Qatlib.Tests.QSPPiScanRegression

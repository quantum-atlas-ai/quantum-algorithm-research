import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicExpCalls
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimExpCallRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

-- G252: the entire old result, including cutoff, squarings and all counters.
example : ∀ (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ),
    (gaussianScanIntegerExp a x B b).value = gaussianCountedIntegerExp a x B b :=
  gaussian_scan_integer_exp_value
#print axioms gaussian_scan_integer_exp_value

-- G253: the original strict-step predicate pays the full producer charge.
example : ∀ (a : ℕ) (x : GaussianDyadicScalar) (B b W : ℕ),
    GaussianExpWorkBounded a x B b W →
    let n := gaussianExpTerms B (b + 2)
    let h := gaussianExpScale B
    (gaussianScanIntegerExp a x B b).charge ≤
      268435456 * (n + h + 1) * (W + a + B + b + n + h + 32)^2 :=
  gaussian_scan_integer_exp_certificate
#print axioms gaussian_scan_integer_exp_certificate

-- G254: no word-budget or endpoint hypothesis is added to the caller.
example : ∀ (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ),
    let n := gaussianExpTerms B (b + 2)
    let h := gaussianExpScale B
    (gaussianScanIntegerExp a x B b).charge ≤ 268435456 * (n + h + 1) *
      (gaussianIntegerExpBits a x B b + a + B + b + n + h + 32)^2 :=
  gaussian_scan_integer_exp_charge
#print axioms gaussian_scan_integer_exp_charge

-- Kernel-checked numerical values, using the proved whole-record erasure.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
example : (gaussianScanIntegerExp 0 (0, 1) 0 1).value.value = (1, 1) := by
  rw [gaussian_scan_integer_exp_value]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
example : (gaussianScanIntegerExp 0 (-1, -1) 0 1).value.value = (0, -1) := by
  rw [gaussian_scan_integer_exp_value]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
example :
    let r := (gaussianScanIntegerExp 0 (0, 0) 0 0).value
    r.value = (1, 0) ∧ r.terms = 15 ∧ r.squarings = 2 ∧
      r.arithmetic.multiplications = 132 ∧ r.arithmetic.additions = 64 ∧
      r.arithmetic.divisions = 2 := by
  rw [gaussian_scan_integer_exp_value]
  decide

-- Execute the actual binary scans as well, freezing all observed outputs.
/-- info: (1, 1) -/
#guard_msgs in
#eval (gaussianScanIntegerExp 0 (0, 1) 0 1).value.value

/-- info: (0, -1) -/
#guard_msgs in
#eval (gaussianScanIntegerExp 0 (-1, -1) 0 1).value.value

/-- info: (1, 0) -/
#guard_msgs in
#eval (gaussianScanIntegerExp 0 (0, 0) 0 0).value.value

/-- info: 810933 -/
#guard_msgs in
#eval (gaussianScanIntegerExp 0 (0, 0) 0 0).charge

-- The unconditional theorem is consumed on an actual negative complex input.
example :
    let n := gaussianExpTerms 0 (1 + 2)
    let h := gaussianExpScale 0
    (gaussianScanIntegerExp 0 (-1, -1) 0 1).charge ≤ 268435456 * (n + h + 1) *
      (gaussianIntegerExpBits 0 (-1, -1) 0 1 + 0 + 0 + 1 + n + h + 32)^2 :=
  gaussian_scan_integer_exp_charge 0 (-1, -1) 0 1

end Qatlib.Tests.QSPNoReclaimExpCallRegression

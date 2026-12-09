import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicExpScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimExpLoopScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

-- Literal independent expectations for both frozen contracts.
example : ∀ (x : GaussianDyadicScalar) (D : ℕ) (n : ℕ),
    (gaussianScanExpLoop x D n).value = gaussianExpIntegerRun x D n :=
  gaussian_scan_exp_loop_value
#print axioms gaussian_scan_exp_loop_value

example : ∀ (x : GaussianDyadicScalar) (D : ℕ) (n : ℕ) (W : ℕ),
    (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianExpIntegerWork x D i, z.natAbs.size ≤ W) →
    (gaussianScanExpLoop x D n).charge ≤ 65536 * (n + 1) * (W + 16)^2 :=
  gaussian_scan_exp_loop_charge
#print axioms gaussian_scan_exp_loop_charge

-- A negative real coefficient and nonzero imaginary coefficient exercise both
-- cross products and signs. The fourth partial numerator is itself nonreal.
example : (gaussianScanExpLoop (-2, 3) 2 4).value.power = (-119, 120) ∧
    (gaussianScanExpLoop (-2, 3) 2 4).value.numerator = (128, 72) ∧
    (gaussianScanExpLoop (-2, 3) 2 4).value.denominator = 384 ∧
    (gaussianScanExpLoop (-2, 3) 2 4).value.multiplications = 32 ∧
    (gaussianScanExpLoop (-2, 3) 2 4).value.additions = 16 := by
  rw [gaussian_scan_exp_loop_value]
  norm_num [gaussianExpIntegerRun, gaussianIntegerMul, gaussianIntegerScale, gaussianScalarAdd]

-- The old recurrence is total at D=0; the scanned one keeps the same full
-- numerical/counter semantics, including complex powers after zero scaling.
example : (gaussianScanExpLoop (-2, 3) 0 2).value.power = (-5, -12) ∧
    (gaussianScanExpLoop (-2, 3) 0 2).value.numerator = (0, 0) ∧
    (gaussianScanExpLoop (-2, 3) 0 2).value.denominator = 0 ∧
    (gaussianScanExpLoop (-2, 3) 0 2).value.multiplications = 16 ∧
    (gaussianScanExpLoop (-2, 3) 0 2).value.additions = 8 := by
  rw [gaussian_scan_exp_loop_value]
  norm_num [gaussianExpIntegerRun, gaussianIntegerMul, gaussianIntegerScale, gaussianScalarAdd]

example : (gaussianScanExpLoop (0, 0) 0 0).value.power = (1, 0) ∧
    (gaussianScanExpLoop (0, 0) 0 0).value.numerator = (0, 0) ∧
    (gaussianScanExpLoop (0, 0) 0 0).value.denominator = 1 ∧
    (gaussianScanExpLoop (0, 0) 0 0).value.multiplications = 0 ∧
    (gaussianScanExpLoop (0, 0) 0 0).value.additions = 0 := by
  simp [gaussianScanExpLoop]

-- Even zero numerator/input and an empty loop pay the input/header scans.
example : (gaussianScanExpLoop (0, 0) 0 0).charge = 128 := by decide
example : (gaussianScanExpLoop (-2, 3) 2 0).charge = 176 := by decide

-- Concrete word audits include i=n, hence audit the following step as well.
private theorem signed_audit : ∀ i : ℕ, i ≤ 4 →
    ∀ z ∈ gaussianExpIntegerWork (-2, 3) 2 i, z.natAbs.size ≤ 16 := by
  intro i hi
  interval_cases i <;>
    norm_num [gaussianExpIntegerWork, gaussianExpIntegerRun, gaussianIntegerMul,
      gaussianIntegerScale, gaussianScalarAdd, Nat.size] <;> decide

example : (gaussianScanExpLoop (-2, 3) 2 4).charge ≤ 65536 * 5 * 32^2 :=
  gaussian_scan_exp_loop_charge (-2, 3) 2 4 16 signed_audit

private theorem zero_audit : ∀ i : ℕ, i ≤ 2 →
    ∀ z ∈ gaussianExpIntegerWork (0, 0) 0 i, z.natAbs.size ≤ 2 := by
  intro i hi
  interval_cases i <;>
    norm_num [gaussianExpIntegerWork, gaussianExpIntegerRun, gaussianIntegerMul,
      gaussianIntegerScale, gaussianScalarAdd, Nat.size] <;> decide

example : (gaussianScanExpLoop (0, 0) 0 2).charge ≤ 65536 * 3 * 18^2 :=
  gaussian_scan_exp_loop_charge (0, 0) 0 2 2 zero_audit

end Qatlib.Tests.QSPNoReclaimExpLoopScanRegression

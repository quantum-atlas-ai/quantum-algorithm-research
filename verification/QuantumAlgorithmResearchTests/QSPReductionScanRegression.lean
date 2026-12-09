import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReducedAngleScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPReductionScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G272: literal complete frozen type, including all sign/zero cases.
example : ∀ (x y : ℤ),
  let r := gaussianScanIntDivMod x y
  r.value = (x / y, x % y) ∧
  r.charge ≤ 2048 * (x.natAbs.size + y.natAbs.size + 4) ^ 2 ∧
  r.value.1.natAbs.size ≤ x.natAbs.size ∧
  r.value.2.natAbs.size ≤ max x.natAbs.size y.natAbs.size :=
  gaussian_scan_int_divmod_certificate
#print axioms gaussian_scan_int_divmod_certificate

-- G273: literal complete frozen type, including all sign/zero cases.
example : ∀ (a : ℕ) (y : ℤ) (pi : GaussianLogFraction),
  let r := gaussianScanPhaseReduction a y pi
  let R := a + y.natAbs.size + pi.numerator.natAbs.size + pi.denominator.size + 8
  r.value = gaussianPhaseReduction a y pi ∧ r.charge ≤ 131072 * R ^ 2 ∧
  r.value.quotient.natAbs.size ≤ R ∧ r.value.remainder.natAbs.size ≤ R ∧ r.value.denominator.size ≤ R :=
  gaussian_scan_phase_reduction_certificate
#print axioms gaussian_scan_phase_reduction_certificate

-- G274: literal complete frozen type, including all sign/zero cases.
example : ∀ (a b : ℕ) (y : ℤ),
  let r := gaussianScanReducedAngle a y b
  r.value = gaussianReducedAngle a y b ∧
  r.charge ≤ (2 : ℕ) ^ 40 * (a + b + y.natAbs.size + 80) ^ 5 :=
  gaussian_scan_reduced_angle_certificate
#print axioms gaussian_scan_reduced_angle_certificate

-- One binary divmod, with all signs and the total zero-divisor branch.
example : (gaussianScanIntDivMod (-7) 3).value = (-3, 2) := by decide
example : (gaussianScanIntDivMod (-7) (-3)).value = (3, 2) := by decide
example : (gaussianScanIntDivMod 7 (-3)).value = (-2, 1) := by decide
example : (gaussianScanIntDivMod (-7) 0).value = (0, -7) := by decide

-- Arbitrary supplied fractions are supported; positivity is not an input premise.
example : (gaussianScanPhaseReduction 0 (-7) ⟨-3, 2⟩).value.quotient = 3 ∧
    (gaussianScanPhaseReduction 0 (-7) ⟨-3, 2⟩).value.remainder = 4 ∧
    (gaussianScanPhaseReduction 0 (-7) ⟨-3, 2⟩).value.denominator = 2 := by decide
example : (gaussianScanPhaseReduction 0 (-7) ⟨0, 2⟩).value.quotient = 0 ∧
    (gaussianScanPhaseReduction 0 (-7) ⟨0, 2⟩).value.remainder = -14 := by decide
example (a b : ℕ) : (gaussianScanReducedAngle a 0 b).value = 0 := by
  rw [gaussian_scan_reduced_angle_value]
  simp [gaussianReducedAngle, gaussianPhaseReduction]

-- The returned angle is the quotient of the same paid pi/reduction results.
example (a b : ℕ) (y : ℤ) :
    let K := (gaussianScanNatAdd (gaussianScanNatAdd b (gaussianScanNatSize y.natAbs).value).value 2).value
    let pi := gaussianScanPi K
    let r := gaussianScanPhaseReduction a y pi.value.value
    let p := gaussianScanNatAdd b 3
    let scale := gaussianScanNatCast (gaussianScanNatPow2 p.value).value
    (gaussianScanReducedAngle a y b).value =
      (gaussianScanIntDiv (gaussianScanIntMul scale.value r.value.remainder).value r.value.denominator).value := rfl

end Qatlib.Tests.QSPReductionScanRegression

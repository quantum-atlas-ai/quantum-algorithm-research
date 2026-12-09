import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFullExpScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPFullExpScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G254: every field of the original exp record is retained.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  (gaussianScanIntegerExp a x B b).value = gaussianCountedIntegerExp a x B b :=
  gaussian_scan_integer_exp_value
#print axioms gaussian_scan_integer_exp_value

-- G255: complete frozen type; no parameter/counter bounds added as premises.
example : ∀ (a B b W : ℕ) (x : GaussianDyadicScalar),
  GaussianExpWorkBounded a x B b W →
  let n := gaussianExpTerms B (b + 2)
  let h := gaussianExpScale B
  (gaussianScanIntegerExp a x B b).charge ≤ 4194304 * (n + h + 2) * (W + 16) ^ 2 :=
  gaussian_scan_integer_exp_charge
#print axioms gaussian_scan_integer_exp_charge

-- G256: original input norm, same actual error and whole scalar scan charge.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  ‖gaussianScalarDecode a x‖ ≤ (B : ℝ) →
  let r := gaussianScanIntegerExp a x B b
  let n := gaussianExpTerms B (b + 2)
  let h := gaussianExpScale B
  let W := gaussianIntegerExpBits a x B b
  ‖gaussianScalarDecode b r.value.value - Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b ∧
  r.charge ≤ 4194304 * (n + h + 2) * (W + 16) ^ 2 :=
  gaussian_scan_integer_exp_certificate
#print axioms gaussian_scan_integer_exp_certificate

-- Definition-level actual setup -> Taylor -> restoration -> paid finish.
example (a B b : ℕ) (x : GaussianDyadicScalar) :
    let setup := gaussianScanExpSetup a B b
    let r := gaussianScanExpLoop x setup.value.denominator setup.value.terms
    let q := gaussianScanSquareLoop ⟨r.value.numerator, r.value.denominator⟩ setup.value.squarings
    let finish := gaussianScanExpFinish b setup.value.terms setup.value.squarings r.value q.value
    (gaussianScanIntegerExp a x B b).value = finish.value ∧
    (gaussianScanIntegerExp a x B b).charge = setup.charge + r.charge + q.charge + finish.charge :=
  ⟨rfl, rfl⟩

-- No large grid or exp loop is needed to execute parameter selection.
example : (gaussianScanExpSetup 0 0 0).value = ⟨15, 2, 4⟩ := by
  rw [gaussian_scan_exp_setup_value]
  rfl
example (a B b : ℕ) : (gaussianScanExpSetup a B b).value.denominator = 2 ^ (a + gaussianExpScale B) := by
  rw [gaussian_scan_exp_setup_value]

-- Signed final division is downward, and old counters are actually updated.
example : (gaussianScanExpFinish 1 1 1 ⟨(1, 0), (0, 0), 1, 8, 4⟩
    ⟨⟨(-3, 5), 4⟩, 5, 2⟩).value.value = (-2, 2) := by decide
example : (gaussianScanExpFinish 1 1 1 ⟨(1, 0), (0, 0), 1, 8, 4⟩
    ⟨⟨(-3, 5), 4⟩, 5, 2⟩).value.arithmetic = ⟨15, 6, 2⟩ := rfl

end Qatlib.Tests.QSPFullExpScanRegression

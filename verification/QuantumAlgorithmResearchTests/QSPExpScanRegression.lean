import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScanIntegration
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPExpScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G245: literal complete frozen type, not just the final numerical pair.
example :
  (∀ (x : GaussianDyadicScalar) (D n : ℕ),
    (gaussianScanExpLoop x D n).value = gaussianExpIntegerRun x D n) ∧
  (∀ (x : GaussianIntegerFraction) (h : ℕ),
    (gaussianScanSquareLoop x h).value = gaussianIntegerSquareRun x h) ∧
  (∀ (a B b : ℕ) (x : GaussianDyadicScalar),
    (gaussianLoopScanIntegerExp a x B b).value = gaussianCountedIntegerExp a x B b) :=
  gaussian_exp_scan_erasure
#print axioms gaussian_exp_scan_erasure

-- G246: empty-loop input reads are not erased from the charge.
example : ∀ (x : GaussianDyadicScalar) (D n W : ℕ),
  GaussianScalarBits x W → D.size ≤ W →
  (∀ i : ℕ, i < n → ∀ z ∈ gaussianExpIntegerWork x D i, z.natAbs.size ≤ W) →
  (gaussianScanExpLoop x D n).charge ≤ 32768 * (n + 1) * (W + n.size + 8) ^ 2 :=
  gaussian_scan_exp_loop_charge
#print axioms gaussian_scan_exp_loop_charge

-- G247: numerical work lists do not silently make the structural index free.
example : ∀ (x : GaussianIntegerFraction) (h W : ℕ),
  GaussianFractionBits x W →
  (∀ i : ℕ, i < h → ∀ z ∈ gaussianIntegerSquareWork x i, z.natAbs.size ≤ W) →
  (gaussianScanSquareLoop x h).charge ≤ 32768 * (h + 1) * (W + h.size + 8) ^ 2 :=
  gaussian_scan_square_loop_charge
#print axioms gaussian_scan_square_loop_charge

example (x : GaussianDyadicScalar) (D : ℕ) :
    (gaussianScanExpLoop x D 0).charge = x.1.natAbs.size + x.2.natAbs.size + D.size + 8 := rfl
example (x : GaussianIntegerFraction) :
    (gaussianScanSquareLoop x 0).charge =
      x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size + 8 := rfl
example (x : GaussianDyadicScalar) (n : ℕ) :
    (gaussianScanExpLoop x 0 n).value = gaussianExpIntegerRun x 0 n :=
  gaussian_scan_exp_loop_value x 0 n

example : (gaussianScanExpLoop (-2, 3) 4 2).value.power = (-5, -12) ∧
    (gaussianScanExpLoop (-2, 3) 4 2).value.numerator = (16, 24) ∧
    (gaussianScanExpLoop (-2, 3) 4 2).value.denominator = 32 ∧
    (gaussianScanExpLoop (-2, 3) 4 2).value.multiplications = 16 ∧
    (gaussianScanExpLoop (-2, 3) 4 2).value.additions = 8 := by
  rw [gaussian_scan_exp_loop_value]; decide

example : (gaussianScanSquareLoop ⟨(-2, 3), 4⟩ 1).value.value.numerator = (-5, -12) ∧
    (gaussianScanSquareLoop ⟨(-2, 3), 4⟩ 1).value.value.denominator = 16 ∧
    (gaussianScanSquareLoop ⟨(-2, 3), 4⟩ 1).value.multiplications = 5 ∧
    (gaussianScanSquareLoop ⟨(-2, 3), 4⟩ 1).value.additions = 2 := by
  rw [gaussian_scan_square_loop_value]; decide

-- Definition-level consumer test: the charged Taylor output is the input to
-- charged squaring, and that returned fraction is used in the final division.
example (a B b : ℕ) (x : GaussianDyadicScalar) :
    let h := gaussianExpScale B
    let n := gaussianExpTerms B (b + 2)
    let r := gaussianScanExpLoop x (2 ^ (a + h)) n
    let q := gaussianScanSquareLoop ⟨r.value.numerator, r.value.denominator⟩ h
    (gaussianLoopScanIntegerExp a x B b).value.value =
      (((2 : ℤ) ^ b * q.value.value.numerator.1) / (q.value.value.denominator : ℤ),
        ((2 : ℤ) ^ b * q.value.value.numerator.2) / (q.value.value.denominator : ℤ)) ∧
    (gaussianLoopScanIntegerExp a x B b).charge = r.charge + q.charge := by
  exact ⟨rfl, rfl⟩

-- G248: original complete audit supplies all loop premises, with no extras.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianLoopScanIntegerExp a x B b
  r.value = gaussianCountedIntegerExp a x B b ∧
  (∀ W : ℕ, GaussianExpWorkBounded a x B b W →
    let n := gaussianExpTerms B (b + 2)
    let h := gaussianExpScale B
    r.charge ≤ 32768 * (n + h + 2) * (W + n.size + h.size + 8) ^ 2) :=
  gaussian_loop_scan_integer_exp_certificate
#print axioms gaussian_loop_scan_integer_exp_certificate

-- G249: full split record equality is unconditional, not only the output pair.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianLoopScanSplitCore a x B b
  r.value = gaussianOptimizedSplitCore a x B b ∧
  (∀ W : ℕ, GaussianSplitAllWorkBounded a x B b W →
    let T := gaussianSplitExpLoopSteps B b
    r.charge ≤ 32768 * T * (W + 2 * T.size + 8) ^ 2) :=
  gaussian_loop_scan_split_core_certificate
#print axioms gaussian_loop_scan_split_core_certificate

-- G250: only the original real-part bound; no hidden intermediate premise.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  |(gaussianScalarDecode a x).re| ≤ (B : ℝ) →
  let r := gaussianLoopScanSplitCore a x B b
  let S := gaussianSplitSize a B b x
  let T := gaussianSplitExpLoopSteps B b
  ‖gaussianScalarDecode b r.value.value - Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b ∧
  GaussianScalarBits r.value.value (b + 2 * B + 3) ∧
  r.charge ≤ 32768 * T * (65536 * S ^ 3 + 2 * T.size + 8) ^ 2 :=
  gaussian_loop_scan_split_input_certificate
#print axioms gaussian_loop_scan_split_input_certificate

-- Both actual exp calls contribute their loop charges; neither is a side run.
example (a B b : ℕ) (x : GaussianDyadicScalar) :
    let p := gaussianSplitPrecision B b
    let pi := gaussianCountedPi (p + x.2.natAbs.size + 2)
    let r := gaussianPhaseReduction a x.2 pi.value
    let angle := ((2 : ℤ) ^ (p + 3) * r.remainder) / r.denominator
    (gaussianLoopScanSplitCore a x B b).charge =
      (gaussianLoopScanIntegerExp a (x.1, 0) B p).charge +
      (gaussianLoopScanIntegerExp (p + 3) (0, angle) 8 (p + 3)).charge := rfl

end Qatlib.Tests.QSPExpScanRegression

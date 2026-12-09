import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteLog
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPStrictFiniteLogRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G493: independent complete literal type.
example : ∀ (a : ℕ) (x : GaussianDyadicScalar),
  (gaussianBinaryDefectCore 1 ((2 : ℤ) ^ (2 * a)) x).value = strictFiniteDefect a x ∧
  (strictFiniteDefect a x : ℝ) / (2 : ℝ) ^ (2 * a) = 1 - ‖gaussianScalarDecode a x‖ ^ 2 :=
  strict_finite_defect_value
#print axioms strict_finite_defect_value

-- G494: independent complete literal type.
example : ∀ (a u b : ℕ) (x : GaussianDyadicScalar) (z : ℂ),
  ‖z‖ ≤ 1 - 1 / (2 : ℝ) ^ u →
  ‖gaussianScalarDecode a x - z‖ ≤ 1 / (2 : ℝ) ^ (u + b + 6) →
  0 < strictFiniteDefect a x ∧
  (1 / (2 : ℝ) ^ u) / 2 ≤ (strictFiniteDefect a x : ℝ) / (2 : ℝ) ^ (2 * a) ∧
  |(strictFiniteDefect a x : ℝ) / (2 : ℝ) ^ (2 * a) - (1 - ‖z‖ ^ 2)| ≤
    3 / (2 : ℝ) ^ (u + b + 6) :=
  strict_finite_defect_positive
#print axioms strict_finite_defect_positive

-- G495: independent complete literal type.
example : ∀ (a u b : ℕ) (x : GaussianDyadicScalar) (z : ℂ),
  ‖z‖ ≤ 1 - 1 / (2 : ℝ) ^ u →
  ‖gaussianScalarDecode a x - z‖ ≤ 1 / (2 : ℝ) ^ (u + b + 6) →
  let v := (strictFiniteDefect a x).toNat
  let r := gaussianIntegerLogLive (2 * a) v b
  0 < v ∧ r.previous = gaussianScanIntegerLog (2 * a) v b ∧
  ‖gaussianScalarDecode b r.previous.value.value -
    ((Real.log (1 - ‖z‖ ^ 2) : ℝ) : ℂ)‖ ≤ 2 / (2 : ℝ) ^ b :=
  strict_finite_live_log_error
#print axioms strict_finite_live_log_error

-- G496: independent complete literal type.
example : ∀ (d k u b : ℕ) (input : GaussianDyadicInput d), d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤
    1 - 1 / (2 : ℝ) ^ u) →
  let r := strictFiniteLogRun d k u b input
  r.firstPrecision = gaussianFFTPrecision k 1 (u + b + 6) ∧
  (∀ j : Fin (2 ^ k),
    r.defects[j.val].value = strictFiniteDefect r.firstPrecision r.first.values[j.val] ∧
    0 < r.defects[j.val].value ∧
    r.logs[j.val] = gaussianIntegerLogLive (2 * r.firstPrecision) r.defects[j.val].value.toNat b ∧
    r.values[j.val] = r.logs[j.val].previous.value.value ∧
    ‖gaussianScalarDecode b r.values[j.val] - strictFiniteLogReference k (gaussianDyadicDecode input) j‖ ≤
      2 / (2 : ℝ) ^ b) :=
  strict_finite_log_run_certificate
#print axioms strict_finite_log_run_certificate

-- G497: independent complete literal type.
example : ∀ (u : ℕ) (z : ℂ), ‖z‖ ≤ 1 - 1 / (2 : ℝ) ^ u →
  1 / (2 : ℝ) ^ u ≤ 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 ≤ 1 ∧
  |Real.log (1 - ‖z‖ ^ 2)| ≤ (u : ℝ) + 1 :=
  strict_finite_log_bound
#print axioms strict_finite_log_bound

-- G498: independent complete literal type.
example : ∀ (d u t b : ℕ) (input : GaussianDyadicInput d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤
    1 - 1 / (2 : ℝ) ^ u) →
  let k := strictGramUniformGrid d u t
  let r := strictFiniteSelectedLogRun d u t b input
  2 ^ k ≤ 1048576 * (d + 1) * (4 * (d + 1).size + u + t + 7) * 2 ^ ((u + 2) / 2) ∧
  (∀ j : Fin (2 ^ k), 0 < r.defects[j.val].value ∧
    ‖gaussianScalarDecode b r.values[j.val] - strictFiniteLogReference k (gaussianDyadicDecode input) j‖ ≤
      2 / (2 : ℝ) ^ b ∧ ‖gaussianScalarDecode b r.values[j.val]‖ ≤ (u : ℝ) + 3) :=
  strict_finite_selected_log_certificate
#print axioms strict_finite_selected_log_certificate

-- The zero-floor DC is not the earlier positive-floor numerator.
example : strictFiniteDefect 2 (1,1) = 14 := by decide
example : strictFiniteDefect 2 (1,1) ≠ gaussianIntegerDefect 2 0 (1,1) := by decide
-- Strictness matters: exact saturation gives zero, never a made-up positive log input.
example : strictFiniteDefect 1 (2,0) = 0 := by decide
example : (gaussianBinaryDefectCore 1 ((2:ℤ)^4) (1,1)).value = 14 := by decide
example (d k u b : ℕ) (input : GaussianDyadicInput d) (j : Fin (2^k)) :
    (strictFiniteLogRun d k u b input).values[j.val] =
      (gaussianIntegerLogLive (2*gaussianFFTPrecision k 1 (u+b+6))
        (strictFiniteLogRun d k u b input).defects[j.val].value.toNat b).previous.value.value :=
  by simp only [strictFiniteLogRun,Vector.getElem_map]
example (d k u b : ℕ) (input : GaussianDyadicInput d) (j : Fin (2^k)) :
    (strictFiniteLogRun d k u b input).defects[j.val].value =
      strictFiniteDefect (gaussianFFTPrecision k 1 (u+b+6))
        (strictFiniteLogRun d k u b input).first.values[j.val] :=
  strict_finite_log_defect_eq d k u b input j

end Qatlib.Tests.QSPStrictFiniteLogRegression

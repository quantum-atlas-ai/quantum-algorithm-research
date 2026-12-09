import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLifetimeBounds
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPLogLifetimeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G371: full frozen type.
example : ∀ (x y : ℤ) (D : ℕ),
  ((gaussianScanIntMulLive x y).previous = gaussianScanIntMul x y ∧
    (gaussianScanIntMulLive x y).peak ≤ 128 * (x.natAbs.size + y.natAbs.size + 4) ^ 2) ∧
  ((gaussianScanIntDivLive x D).previous = gaussianScanIntDiv x D ∧
    (gaussianScanIntDivLive x D).peak ≤ 256 * (x.natAbs.size + D.size + 4) ^ 2) :=
  gaussian_log_final_live_primitives
#print axioms gaussian_log_final_live_primitives

-- G372: full frozen type.
example : ∀ (xs : List (ℕ × ℕ)) (W P : ℕ),
  (∀ x ∈ xs, x.1 ≤ W ∧ x.2 ≤ P) →
  gaussianNumericSequencePeak xs ≤ xs.length * W + P :=
  gaussian_numeric_sequence_peak_bound
#print axioms gaussian_numeric_sequence_peak_bound

-- G373: full frozen type.
example : ∀ (e u b : ℕ),
  (gaussianIntegerLogLive e u b).previous = gaussianScanIntegerLog e u b :=
  gaussian_integer_log_live_previous
#print axioms gaussian_integer_log_live_previous

-- G374: full frozen type.
example : ∀ (e u b W : ℕ), GaussianLogWorkBounded e u b W →
  (gaussianIntegerLogLive e u b).peak ≤
    16 * (gaussianLogTerms e u (b + 2) + 1) * (W + 16) + 32768 * (W + 16) ^ 2 :=
  gaussian_integer_log_live_peak
#print axioms gaussian_integer_log_live_peak

-- G375: full frozen type.
example : ∀ (e u b W : ℕ), GaussianLogWorkBounded e u b W →
  let r := gaussianIntegerLogLive e u b
  r.previous = gaussianScanIntegerLog e u b ∧ r.previous.value = gaussianCountedIntegerLog e u b ∧
  r.previous.charge ≤ 131072 * (gaussianLogTerms e u (b + 2) + 1) * (W + 16) ^ 2 ∧
  r.peak ≤ 16 * (gaussianLogTerms e u (b + 2) + 1) * (W + 16) + 32768 * (W + 16) ^ 2 :=
  gaussian_integer_log_live_certificate
#print axioms gaussian_integer_log_live_certificate

-- G376: full frozen type.
example : ∀ (e u b : ℕ),
  let r := gaussianIntegerLogLive e u b
  e.size + u.size + b.size + 3 ≤ r.peak ∧ gaussianLogResultWords r.previous.value ≤ r.peak :=
  gaussian_integer_log_live_resident
#print axioms gaussian_integer_log_live_resident

example : gaussianNumericSequencePeak [(2, 5), (3, 7)] = 9 := by decide
example : gaussianNumericSequencePeak [] = 0 := by decide
example : (gaussianScanIntDivLive (-7) 3).previous.value = -3 := by decide
example : (gaussianScanIntDivLive (-7) 0).previous.value = 0 := by decide
example : (gaussianScanIntMulLive (-7) 3).previous.value = -21 := by decide
example (e b : ℕ) : (gaussianIntegerLogLive e 0 b).previous = gaussianScanIntegerLog e 0 b :=
  gaussian_integer_log_live_previous e 0 b
end Qatlib.Tests.QSPLogLifetimeRegression

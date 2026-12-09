import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTPrimitive
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPFFTPrimitiveRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G337: complete frozen type.
example : ∀ (D k : ℕ) (t : GaussianFFTStoredTable k) (xs : Vector GaussianDyadicScalar (2 ^ k)),
  (gaussianFFTPrimitiveLive D k t xs).previous = gaussianFFTLifetime D k t xs ∧
  (gaussianFFTPrimitiveLivePositive D k t xs).previous = gaussianFFTLifetimePositive D k t xs :=
  gaussian_fft_primitive_records
#print axioms gaussian_fft_primitive_records

-- G338: complete frozen type.
example : ∀ (D k W : ℕ) (t : GaussianFFTStoredTable k) (xs : Vector GaussianDyadicScalar (2 ^ k)),
  GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t) (fun j => xs[j.val]) (2 ^ W - 1) →
  (gaussianFFTPrimitiveLive D k t xs).peak ≤ 16384 * (W + 4) ^ 2 :=
  gaussian_fft_primitive_peak
#print axioms gaussian_fft_primitive_peak

-- G339: complete frozen type.
example : ∀ (D k W : ℕ) (t : GaussianFFTStoredTable k) (xs : Vector GaussianDyadicScalar (2 ^ k)),
  GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t) (fun j => gaussianScalarConj xs[j.val]) (2 ^ W - 1) →
  (gaussianFFTPrimitiveLivePositive D k t xs).peak ≤ 16384 * (W + 4) ^ 2 :=
  gaussian_fft_primitive_positive_peak
#print axioms gaussian_fft_primitive_positive_peak

-- G340: complete frozen type.
example : ∀ (D k W : ℕ) (t : GaussianFFTStoredTable k) (xs : Vector GaussianDyadicScalar (2 ^ k)),
  GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t) (fun j => gaussianScalarConj xs[j.val]) (2 ^ W - 1) →
  let r := gaussianFFTPrimitiveLivePositive D k t xs
  r.previous = gaussianFFTLifetimePositive D k t xs ∧
  r.previous.peak + r.peak ≤ 64 * 2 ^ k * (W + k + 2) + 16384 * (W + 4) ^ 2 :=
  gaussian_fft_primitive_combined
#print axioms gaussian_fft_primitive_combined

example (D : ℕ) (table : GaussianFFTStoredTable 0) (xs : Vector GaussianDyadicScalar 1) :
    (gaussianFFTPrimitiveLive D 0 table xs).peak = 0 := rfl
example (D : ℕ) (table : GaussianFFTStoredTable 0) (xs : Vector GaussianDyadicScalar 1) :
    (gaussianFFTPrimitiveLivePositive D 0 table xs).peak = 0 := rfl
example (D k : ℕ) (table : GaussianFFTStoredTable k) (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    (gaussianFFTPrimitiveLivePositive D k table xs).peak =
      (gaussianFFTPrimitiveLive D k table (xs.map gaussianScalarConj)).peak := rfl
end Qatlib.Tests.QSPFFTPrimitiveRegression

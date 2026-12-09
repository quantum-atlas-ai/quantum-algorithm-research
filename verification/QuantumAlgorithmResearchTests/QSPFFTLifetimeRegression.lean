import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTLifetime
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPFFTLifetimeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G315: complete frozen literal.
example : ∀ (D k : ℕ) (t : GaussianFFTStoredTable k)
  (xs : Vector GaussianDyadicScalar (2 ^ k)),
  (gaussianFFTLifetime D k t xs).previous = gaussianFFTControl D k t xs ∧
  (gaussianFFTLifetimePositive D k t xs).previous = gaussianFFTControlPositive D k t xs :=
  gaussian_fft_lifetime_records
#print axioms gaussian_fft_lifetime_records

-- G316: complete frozen literal.
example : ∀ (n W : ℕ) (xs : Vector GaussianDyadicScalar n),
  (∀ j : Fin n, GaussianScalarBits xs[j.val] W) →
  gaussianVectorFootprint xs ≤ n.size + 1 + n * (2 * W + 2) :=
  gaussian_vector_footprint_bound
#print axioms gaussian_vector_footprint_bound

-- G317: complete frozen literal.
example : ∀ (D k W : ℕ) (t : GaussianFFTStoredTable k)
  (xs : Vector GaussianDyadicScalar (2 ^ k)),
  GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t)
    (fun j => xs[j.val]) (2 ^ W - 1) →
  (gaussianFFTLifetime D k t xs).peak ≤ 32 * 2 ^ k * (W + k + 2) :=
  gaussian_fft_lifetime_peak_bound
#print axioms gaussian_fft_lifetime_peak_bound

-- G318: complete frozen literal.
example : ∀ (D k W : ℕ) (t : GaussianFFTStoredTable k)
  (xs : Vector GaussianDyadicScalar (2 ^ k)),
  GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t)
    (fun j => gaussianScalarConj xs[j.val]) (2 ^ W - 1) →
  (gaussianFFTLifetimePositive D k t xs).peak ≤ 64 * 2 ^ k * (W + k + 2) :=
  gaussian_fft_lifetime_positive_peak_bound
#print axioms gaussian_fft_lifetime_positive_peak_bound

-- G319: complete frozen literal.
example : ∀ (D k : ℕ) (t : GaussianFFTStoredTable k)
  (xs : Vector GaussianDyadicScalar (2 ^ k)),
  (gaussianVectorFootprint xs ≤ (gaussianFFTLifetime D k t xs).peak ∧
    gaussianVectorFootprint (gaussianFFTLifetime D k t xs).previous.binary.run.values ≤
      (gaussianFFTLifetime D k t xs).peak) ∧
  (gaussianVectorFootprint xs ≤ (gaussianFFTLifetimePositive D k t xs).peak ∧
    gaussianVectorFootprint (gaussianFFTLifetimePositive D k t xs).previous.binary.run.values ≤
      (gaussianFFTLifetimePositive D k t xs).peak) :=
  gaussian_fft_lifetime_resident_bounds
#print axioms gaussian_fft_lifetime_resident_bounds

-- Empty stored vector keeps its logical length header.
example : gaussianVectorFootprint (#v[] : Vector GaussianDyadicScalar 0) = 1 := by
  simp only [gaussianVectorFootprint, Fin.sum_univ_zero, Nat.size_zero, Nat.add_zero]
-- The second child runs with the first result retained, not both peaks live.
example : gaussianFFTLiveMerge 3 2 2 5 7 11 13 101 103 = 115 := by decide
-- The base case returns the identical input and has a nonzero data footprint.
example (D : ℕ) (t : GaussianFFTStoredTable 0) (xs : Vector GaussianDyadicScalar (2 ^ 0)) :
    (gaussianFFTLifetime D 0 t xs).previous.binary.run.values = xs := rfl
example (D : ℕ) (t : GaussianFFTStoredTable 0) (xs : Vector GaussianDyadicScalar (2 ^ 0)) :
    (gaussianFFTLifetime D 0 t xs).peak = gaussianVectorFootprint xs := rfl
end Qatlib.Tests.QSPFFTLifetimeRegression

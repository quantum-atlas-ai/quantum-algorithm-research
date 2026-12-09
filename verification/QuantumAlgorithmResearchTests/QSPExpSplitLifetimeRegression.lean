import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpSplitLifetime
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPExpSplitLifetimeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G413: complete independent literal.
example : (∀ (a B b : ℕ) (x : GaussianDyadicScalar),
    (gaussianExpLiveSplitCore a x B b).previous = gaussianControlledSplitCore a x B b) ∧
  (∀ (a B b m : ℕ) (xs : Vector GaussianDyadicScalar m),
    (gaussianExpLiveSplitArray a B b xs).previous = gaussianControlledSplitArray a B b xs) :=
  gaussian_exp_split_lifetime_records
#print axioms gaussian_exp_split_lifetime_records

-- G414: complete independent literal.
example : ∀ (a B b W : ℕ) (x : GaussianDyadicScalar),
  GaussianSplitAllWorkBounded a x B b W →
  (gaussianExpLiveSplitCore a x B b).expScalarPeak ≤
    128 * gaussianSplitExpLoopSteps B b * (W + 32) + 1048576 * (W + 32) ^ 2 :=
  gaussian_exp_split_lifetime_peak
#print axioms gaussian_exp_split_lifetime_peak

-- G415: complete independent literal.
example : ∀ (a B b m W : ℕ) (xs : Vector GaussianDyadicScalar m),
  (∀ j : Fin m, GaussianSplitAllWorkBounded a xs[j.val] B b W) →
  (gaussianExpLiveSplitArray a B b xs).expScalarPeak ≤
    128 * gaussianSplitExpLoopSteps B b * (W + 32) + 1048576 * (W + 32) ^ 2 :=
  gaussian_exp_split_array_lifetime_peak
#print axioms gaussian_exp_split_array_lifetime_peak

example (a B b : ℕ) : (gaussianExpLiveSplitArray a B b (#v[] : Vector GaussianDyadicScalar 0)).expScalarPeak = 0 := by
  simp [gaussianExpLiveSplitArray]
example (a B b : ℕ) (x : GaussianDyadicScalar) :
    let s := gaussianScanSplitSetup B b
    let realExp := gaussianIntegerExpLive a (x.1, 0) B s.value.1
    let paid := gaussianExtendedReducedAngle a x.2 s.value.1
    let phaseExp := gaussianIntegerExpLive s.value.2 (0, paid.value) 8 s.value.2
    (gaussianExpLiveSplitCore a x B b).expScalarPeak = max realExp.peak phaseExp.peak := rfl
end Qatlib.Tests.QSPExpSplitLifetimeRegression

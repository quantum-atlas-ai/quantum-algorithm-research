import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSquareLoopLifetimeBounds
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPSquareLoopLifetimeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G398: complete frozen literal.
example : ∀ (x : GaussianIntegerFraction) (h : ℕ),
  (gaussianSquareLoopLive x h).previous = gaussianScanSquareLoop x h :=
  gaussian_square_loop_live_previous
#print axioms gaussian_square_loop_live_previous

-- G399: complete frozen literal.
example : ∀ (x : GaussianIntegerFraction) (h W : ℕ),
  GaussianFractionBits x W →
  (∀ i : ℕ, i < h → ∀ z ∈ gaussianIntegerSquareWork x i, z.natAbs.size ≤ W) →
  let r := gaussianSquareLoopLive x h
  r.previous.value = gaussianIntegerSquareRun x h ∧
  r.previous.charge ≤ 32768 * (h + 1) * (W + h.size + 8) ^ 2 ∧
  r.peak ≤ 16 * (h + 1) * (W + h.size + 16) + 65536 * (W + h.size + 16) ^ 2 :=
  gaussian_square_loop_live_certificate
#print axioms gaussian_square_loop_live_certificate

-- G400: complete frozen literal.
example : ∀ (x : GaussianIntegerFraction) (h : ℕ),
  let r := gaussianSquareLoopLive x h
  x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size + h.size + 4 ≤ r.peak ∧
  gaussianSquareStateWords r.previous.value ≤ r.peak :=
  gaussian_square_loop_live_resident
#print axioms gaussian_square_loop_live_resident

example (x : GaussianIntegerFraction) : (gaussianSquareLoopLive x 0).previous.value = ⟨x, 0, 0⟩ := rfl
example : (gaussianSquareLoopLive ⟨(2, -3), 7⟩ 1).previous.value = ⟨⟨(-5, -12), 49⟩, 5, 2⟩ := rfl
example : (gaussianSquareLoopLive ⟨(1, 1), 0⟩ 1).previous.value = ⟨⟨(0, 2), 0⟩, 5, 2⟩ := rfl
example (x : GaussianIntegerFraction) (h : ℕ) :
    (gaussianSquareLoopLive x (h + 1)).previous.value.value.numerator =
      (gaussianScanComplexMulLive (gaussianSquareLoopLive x h).previous.value.value.numerator
        (gaussianSquareLoopLive x h).previous.value.value.numerator).previous.value := rfl

end Qatlib.Tests.QSPSquareLoopLifetimeRegression

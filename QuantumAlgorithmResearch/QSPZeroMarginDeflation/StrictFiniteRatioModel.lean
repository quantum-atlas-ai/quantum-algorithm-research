module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteFourierModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRatioFFTModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramDyadicGridModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Finite zero-floor ratio samples reuse the actual first transform from the
live log/half run. Exact integer products have the sum of both precisions.
No comparison factor, real selector or ideal fourth transform is executed. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def strictFiniteRatioNegConj (x : GaussianDyadicScalar) : GaussianDyadicScalar := (-x.1, x.2)

def strictFiniteRatioExpPrecision (k u v : ℕ) : ℕ :=
  (gaussianOptimizedPrecisions k u v).last + 2 * (u + 1) + 4

noncomputable def strictFiniteRatioReference {d : ℕ} (p : Fin (d + 1) → ℂ)
    (k : ℕ) : Fin (2 ^ k) → ℂ := fun j =>
  (generalFloorInput p).eval (strictRatioFFTOmega k ^ j.val) *
    Complex.exp (-star ((sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j))

structure StrictFiniteRatioRun (d k : ℕ) where
  expPrecision : ℕ
  samplePrecision : ℕ
  half : StrictFiniteHalfRun k
  exponentials : Vector GaussianDyadicScalar (2 ^ k)
  samples : Vector GaussianDyadicScalar (2 ^ k)
  fourth : GaussianDyadicFFTRun k
  output : GaussianDyadicArray d

def strictFiniteRatioRun (d k u v : ℕ) (input : GaussianDyadicInput d) : StrictFiniteRatioRun d k :=
  let b := strictFiniteRatioExpPrecision k u v
  let half := strictFiniteHalfRun d k u (b + 2 * (u + 1) + 3) input
  let es := half.third.values.map (fun x => gaussianSplitExp half.precision
    (strictFiniteRatioNegConj x) (u + 2) b)
  let c := half.logRun.firstPrecision + b
  let samples := Vector.ofFn (fun j : Fin (2 ^ k) =>
    gaussianIntegerMul half.logRun.first.values[j.val] es[j.val])
  let fourth := gaussianDyadicFFT c k (gaussianDirectTwiddles c k) (fun j => samples[j.val])
  let output : GaussianDyadicArray d := ⟨c + k, Vector.ofFn (fun i : Fin (d + 1) =>
    fourth.values[(Fin.ofNat (2 ^ k) i.val).val])⟩
  ⟨b, c, half, es, samples, fourth, output⟩

def strictFiniteRatioGrid (d u t : ℕ) : ℕ := strictGramDyadicGrid d u (t + u + 10)

def strictFiniteRatioOutput (d u t : ℕ) (input : GaussianDyadicInput d) : GaussianDyadicArray d :=
  (strictFiniteRatioRun d (strictFiniteRatioGrid d u t) u (t + 2) input).output

/-- A shifted finite vector from the SAME full ratio result, not another FFT. -/
def strictFiniteRatioLaurentOutput (d u t : ℕ) (input : GaussianDyadicInput (2 * d)) : GaussianDyadicArray d :=
  let a := strictFiniteRatioOutput (2 * d) u t input
  ⟨a.precision, Vector.ofFn (fun j : Fin (d + 1) => a.coefficients[j.val + d]'(by have := j.isLt; omega))⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

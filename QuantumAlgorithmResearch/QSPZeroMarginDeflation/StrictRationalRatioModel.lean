import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRootSafeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRatioFFTModel
set_option backward.isDefEq.respectTransparency false
/-! A finite denominator representation with a second paid precision guard.
Only the coefficient builder executes. Rational-function evaluation below is
its mathematical interpretation, not a claimed finite division oracle, FFT
coefficient decoder or physical phase algorithm. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure StrictRationalRatioView (d u : ℕ) where
  shift : GaussianScanResult ℕ
  denominator : StrictRootSafeView d u
  charge : ℕ

def strictRationalRatioRun (d u t : ℕ) (input : GaussianDyadicArray d) : StrictRationalRatioView d u :=
  let shift := strictRootSafeTargetRun u t
  let denominator := strictRootSafeRun d u shift.value input
  ⟨shift,denominator,shift.charge+denominator.charge⟩

noncomputable def strictRationalRatioPolynomial (d u t : ℕ) (input : GaussianDyadicArray d) : Polynomial ℂ :=
  generalFloorInput (gaussianDyadicDecode (gaussianArrayInput
    (strictRationalRatioRun d u t input).denominator.previous.output))

noncomputable def strictRationalRatioReflected (Q : Polynomial ℂ) (z : ℂ) : ℂ :=
  star (Q.eval ((star z)⁻¹))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

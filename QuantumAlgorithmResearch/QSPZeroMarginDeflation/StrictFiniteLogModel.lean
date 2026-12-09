module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLifetimeModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryPointwiseModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramUniformGridModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Zero-floor finite first FFT and actual integer logarithms. The margin is
only a precision parameter; no positive floor is added to the defect. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

def strictFiniteDefect (a : ℕ) (x : GaussianDyadicScalar) : ℤ :=
  (2 : ℤ) ^ (2 * a) - (x.1 * x.1 + x.2 * x.2)

noncomputable def strictFiniteLogReference {d : ℕ} (k : ℕ)
    (p : Fin (d + 1) → ℂ) : Fin (2 ^ k) → ℂ := fun j =>
  ((Real.log (1 - ‖(generalFloorInput p).eval
    ((Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val)‖ ^ 2) : ℝ) : ℂ)

structure StrictFiniteLogRun (k : ℕ) where
  firstPrecision : ℕ
  first : GaussianDyadicFFTRun k
  defects : Vector GaussianSourceScalarRun (2 ^ k)
  logs : Vector (GaussianPrimitiveLiveRun (GaussianScanResult GaussianCountedLogResult)) (2 ^ k)
  values : Vector GaussianDyadicScalar (2 ^ k)

/-- One finite source/table/FFT run, followed by zero-floor binary squares and
live integer logs. toNat is total; positivity is derived by the public theorem. -/
def strictFiniteLogRun (d k u b : ℕ) (input : GaussianDyadicInput d) : StrictFiniteLogRun k :=
  let a := gaussianFFTPrecision k 1 (u + b + 6)
  let first := generalFloorIntegerSamples d k a (gaussianDirectTwiddles a k)
    (gaussianShortShiftReencode input a)
  let dc := (2 : ℤ) ^ (2 * a)
  let defects := first.values.map (gaussianBinaryDefectCore 1 dc)
  let logs := defects.map (fun x => gaussianIntegerLogLive (2 * a) x.value.toNat b)
  ⟨a, first, defects, logs, logs.map (fun x => x.previous.value.value)⟩

def strictFiniteSelectedLogRun (d u t b : ℕ) (input : GaussianDyadicInput d) :=
  strictFiniteLogRun d (strictGramUniformGrid d u t) u b input

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

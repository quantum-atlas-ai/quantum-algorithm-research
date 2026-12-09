module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Integer quotient/remainder reduction of an arbitrary signed dyadic angle.
The finite Machin fraction is shared. No exact pi or rational evaluation executes.
The existing complete QSP drivers and their precision selectors remain unchanged. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure GaussianPhaseReduction where
  quotient : ℤ
  remainder : ℤ
  denominator : ℕ

/-- Reduce y/2^a modulo twice a supplied finite pi fraction. Positive pi is
required only in the correctness theorem; the integer program is total. -/
def gaussianPhaseReduction (a : ℕ) (y : ℤ) (pi : GaussianLogFraction) : GaussianPhaseReduction :=
  let numerator := y * pi.denominator
  let modulus := (2 : ℤ) ^ (a + 1) * pi.numerator
  ⟨numerator / modulus, numerator % modulus, 2 ^ a * pi.denominator⟩

/-- Precision is chosen before computing the reduction quotient. The extra
pi precision pays for the quotient's magnitude, including negative angles. -/
def gaussianReducedAngle (a : ℕ) (y : ℤ) (b : ℕ) : ℤ :=
  let pi := gaussianIntegerPi (b + y.natAbs.size + 2)
  let r := gaussianPhaseReduction a y pi
  ((2 : ℤ) ^ (b + 3) * r.remainder) / r.denominator

/-- A bounded-angle exp with five restoration squares, followed by integer
precision conversion and component clipping. Not a full optimized QSP driver. -/
def gaussianReducedPhase (a : ℕ) (y : ℤ) (b : ℕ) : GaussianDyadicScalar :=
  let p := b + 3
  let angle := gaussianReducedAngle a y b
  let e := gaussianIntegerDyadicExp p (0, angle) 8 p
  gaussianClampPair b (gaussianShiftScalar p b e.1, gaussianShiftScalar p b e.2)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

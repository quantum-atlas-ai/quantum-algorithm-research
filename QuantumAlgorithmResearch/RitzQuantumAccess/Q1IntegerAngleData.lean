import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmeticModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReductionModel
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicData
set_option backward.isDefEq.respectTransparency false
/-!
# Executed integer core of a periodic Q1 alias angle

The shared finite pi fraction is explicit input. `coreCharge` accounts only for
the two actual binary multiplications and signed division; it does not charge
pi preprocessing, writing the power-of-two shift, the subsequent phase backend
or reversible compilation. The scan fees are the existing declared classical
model, not quantum gate counts or host runtime.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure Q1AngleScanRun where
  numerator : ℤ
  denominator : ℤ
  quotient : ℤ
  coreCharge : ℕ

/-- Execute the multiplication/division core, given a shared integer pi fraction. -/
def q1AngleScan (r : GaussianLogFraction) (N k a : ℕ) : Q1AngleScanRun :=
  let nr := gaussianSignedMul r.numerator (k : ℤ)
  let dr := gaussianSignedMul (r.denominator : ℤ) (N : ℤ)
  let qr := gaussianChargedSignedDivision ((2 : ℤ)^a * nr.value) dr.value.natAbs
  ⟨nr.value, dr.value, qr.value.quotient, nr.charge + dr.charge + qr.charge⟩

/-- Actual dyadic cosine numerator with the constant label decided exactly.
The phase computation is executed, but is not included in `coreCharge`. -/
def q1AngleCosineNumerator (N : ℕ) [NeZero N] (k : Fin N) (a p b : ℕ) : ℤ :=
  if k = 0 then (2 : ℤ)^b else
    (gaussianReducedPhase a (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient b).1

end QuantumAlgorithmResearch.RitzQuantumAccess

import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncodingData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RetainedRitzPipelineData
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Quotient-stage operands for the actual Ritz scalar correction

These definitions specify the existing scalar algorithm's integer operands and
the uniform quotient circuit on their word labels. Numerator/denominator forming,
cosine/pi/phase production, label dispatch and input preparation remain separate
from the quotient kernel's local gate ledger.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

def q1CorrectionDivisionNumerator
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (b : ℕ) (i k : Fin 2 × Fin 2) : ℤ :=
  (2 : ℤ)^b * (L*W*L.transpose) i k

def q1CorrectionDivisionDivisor (K : ℤ) (d : ℕ) : ℕ :=
  ((2 : ℤ)^d*(K*K)).natAbs

def q1CorrectionQuotientKernel (w : ℕ) (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (d b : ℕ) (i k : Fin 2 × Fin 2) : ℤ :=
  booleanWordEncodedSignedDivValue w (q1CorrectionDivisionNumerator L W b i k)
    (q1CorrectionDivisionDivisor K d)

def q1AngleQuotientWidth (N B d b : ℕ) : ℕ :=
  b+2*d+4*(2*N.size+B+7)+15

def q1AngleQuotientOperands (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ)
    (i k : Fin 2 × Fin 2) : ℤ × ℕ :=
  if (j,l)=(0,0) then
    (if i=k ∧ i≠(0,0) then (2 : ℤ)^b else 0,if i=(1,1) then 24 else 12)
  else
    let L := q1AngleRitzLiftScan N j l B
    let P := q1AnglePipelineInverseScan N j l B d
    (q1CorrectionDivisionNumerator L.entries P.entries b i k,
      q1CorrectionDivisionDivisor L.denominator d)

def q1AngleQuotientKernel (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ)
    (i k : Fin 2 × Fin 2) : ℤ :=
  let v := q1AngleQuotientOperands N j l B d b i k
  booleanWordEncodedSignedDivValue (q1AngleQuotientWidth N B d b) v.1 v.2

end QuantumAlgorithmResearch.RitzQuantumAccess

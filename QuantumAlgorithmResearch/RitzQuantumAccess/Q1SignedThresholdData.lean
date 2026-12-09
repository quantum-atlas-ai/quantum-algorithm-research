import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonPhaseData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRitzCorrectionData
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# A paid signed integer entry to the actual comparison threshold word

For an executed b-bit-scale Ritz entry z in [-18*2^b,18*2^b], the offset
z+32*2^b fits b+6 unsigned bits. Its comparison amplitude is z/(32*2^b).
The total residue word is a representation; on the proved input domain there
is no modular reduction or clipping. Scan fees cover the offset power,
cast, signed addition and input/output copies, not a quantum implementation
of the entry computation or frame preparation.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false

structure Q1SignedThresholdRun where
  threshold : ℤ
  charge : ℕ

def q1SignedThresholdScan (b : ℕ) (z : ℤ) : Q1SignedThresholdRun :=
  let pow := gaussianScanNatPow2 (b+5)
  let offset := gaussianScanNatCast pow.value
  let add := gaussianScanIntAdd z offset.value
  ⟨add.value, z.natAbs.size+1+pow.charge+offset.charge+add.charge+
    add.value.natAbs.size+1⟩

def q1SignedThresholdWord (b : ℕ) (z : ℤ) : Reg (b+6) :=
  (bitVecEquiv (b+6)).symm
    ⟨(q1SignedThresholdScan b z).threshold.toNat % 2^(b+6),
      Nat.mod_lt _ (by positivity)⟩

def q1AngleEntryThresholdScan (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) : Q1SignedThresholdRun :=
  let C := q1AngleAllRitzCorrectionScan N j l B d b
  let T := q1SignedThresholdScan b (C.entries i k)
  ⟨T.threshold,C.charge+T.charge⟩

end QuantumAlgorithmResearch.RitzQuantumAccess

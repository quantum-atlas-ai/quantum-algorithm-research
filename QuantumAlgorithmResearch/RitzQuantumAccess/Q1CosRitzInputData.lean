import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosScalarThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ScalarRitzMatrixData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Original angle-cosine words and real frequency at the two-cosine circuit boundary. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

def q1CosRitzCosWidth (N B : ℕ) : ℕ := q1ScalarRitzPrecision N B+1
def q1CosRitzInitialCos (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Reg (2*(q1CosRitzCosWidth N B+1)) :=
  let q := q1ScalarRitzPrecision N B
  let w := q1CosRitzCosWidth N B
  let z : Fin 2 → ℤ := ![q1AngleCosineNumerator N j q q q,q1AngleCosineNumerator N l q q q]
  fun h =>
    let s : Fin 2 := ⟨h.val/(w+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr h.isLt⟩
    let t : Fin (w+1) := ⟨h.val%(w+1),Nat.mod_lt _ (by omega)⟩
    (Fin.snoc (booleanWordEncode w (z s).natAbs) (decide (z s<0)) : Reg (w+1)) t

def q1CosRitzPrefixWidth (N B : ℕ) : ℕ := 2*(q1CosRitzCosWidth N B+1)+2*N.size
def q1CosRitzPrefix (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Reg (q1CosRitzPrefixWidth N B) :=
  let w := q1CosRitzCosWidth N B
  fun h => if hh : h.val < 2*(w+1) then q1CosRitzInitialCos N j l B ⟨h.val,hh⟩
    else booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)
      ⟨h.val-2*(w+1),by have := h.isLt; change h.val < 2*(w+1)+2*N.size at this; omega⟩
def q1CosRitzInput (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (i k : Fin 2 × Fin 2) : Reg (q1CosRitzPrefixWidth N B+4) :=
  q1TailInput (q1CosRitzPrefixWidth N B) (q1CosRitzPrefix N j l B) (q1FormedEntryBits i k)
def q1CosRitzProgram (N B d b : ℕ) : BooleanDAGWord (q1CosRitzPrefixWidth N B+4) (b+6) :=
  q1CosScalarThresholdProgram N.size (q1CosRitzCosWidth N B) (q1ScalarRitzPrecision N B) b d

end QuantumAlgorithmResearch.RitzQuantumAccess

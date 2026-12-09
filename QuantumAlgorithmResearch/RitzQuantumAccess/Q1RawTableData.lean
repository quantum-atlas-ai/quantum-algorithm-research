import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TableMatrixData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivisionData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Decoded views of an arbitrary original coefficient table

The views below are mathematical specifications of supplied physical bits.
They are not graph nodes or instructions to re-encode intermediate integers.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

def q1RawTableWord (w : ℕ) (a : Reg (22*(w+1))) (s : Fin 22) : Reg (w+1) :=
  fun j => a ⟨s.val*(w+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩

def q1RawTableValue (w : ℕ) (a : Reg (22*(w+1))) (s : Fin 22) : ℤ :=
  booleanWordSignedValue w (fun j => q1RawTableWord w a s j.castSucc) (q1RawTableWord w a s (Fin.last w))

def q1RawTableLift (w : ℕ) (a : Reg (22*(w+1))) : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ :=
  fun i j => q1RawTableValue w a
    ⟨3*(2*i.1.val+i.2.val)+j.val,by have := i.1.isLt; have := i.2.isLt; have := j.isLt; omega⟩

def q1RawTableInverse (w : ℕ) (a : Reg (22*(w+1))) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => q1RawTableValue w a ⟨12+3*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩

def q1RawTableCorrection (n w b d : ℕ) (a : Reg (22*(w+1))) (f : Reg (2*n)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  if booleanWordLSBValue (2*n) f=0 then (q1IntegerZeroGreenScan b).entries
  else (q1IntegerRitzCorrectionScan (q1RawTableValue w a 21) (q1RawTableLift w a) (q1RawTableInverse w a) d b).entries

def q1RawTableThresholdWord (b : ℕ) (z : ℤ) : Reg (b+6) :=
  (bitVecEquiv (b+6)).symm ⟨(z+32*(2:ℤ)^b).natAbs%2^(b+6),Nat.mod_lt _ (by positivity)⟩

end QuantumAlgorithmResearch.RitzQuantumAccess

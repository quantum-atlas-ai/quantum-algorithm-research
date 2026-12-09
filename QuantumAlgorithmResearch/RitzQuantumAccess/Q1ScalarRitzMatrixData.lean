import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ScalarRitzThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RitzMatrixData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncodingData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Ritz matrix access supplied only with the six original scalar words

The actual shared graph produces all W/L/K values internally. Scalar and
frequency production at the original input boundary retain separate costs.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1ScalarRitzThresholdProgram q1SchurInverseWordProgram q1SchurInverseWordWidth

def q1ScalarRitzPrecision (N B : ℕ) : ℕ := 2*N.size+B+7
def q1ScalarRitzScalarWidth (N B : ℕ) : ℕ := q1ScalarRitzPrecision N B+4

def q1ScalarRitzScalarInput (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Reg (6*(q1ScalarRitzScalarWidth N B+1)) :=
  let q := q1ScalarRitzPrecision N B
  let w := q1ScalarRitzScalarWidth N B
  let z : Fin 6 → ℤ := ![q1AngleTNumerator N j q q q q,q1AngleTNumerator N l q q q q,
    q1AngleRNumerator N j q q q q q,q1AngleRNumerator N l q q q q q,
    q1AngleSNumerator N j q q q q,q1AngleSNumerator N l q q q q]
  fun h =>
    let s : Fin 6 := ⟨h.val/(w+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr h.isLt⟩
    let t : Fin (w+1) := ⟨h.val%(w+1),Nat.mod_lt _ (by omega)⟩
    (Fin.snoc (booleanWordEncode w (z s).natAbs) (decide (z s<0)) : Reg (w+1)) t

def q1ScalarRitzPrefixWidth (N B : ℕ) : ℕ := 6*(q1ScalarRitzScalarWidth N B+1)+2*N.size

def q1ScalarRitzAnglePrefix (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Reg (q1ScalarRitzPrefixWidth N B) :=
  let w := q1ScalarRitzScalarWidth N B
  fun h => if hh : h.val < 6*(w+1) then q1ScalarRitzScalarInput N j l B ⟨h.val,hh⟩
    else booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)
      ⟨h.val-6*(w+1),by have := h.isLt; change h.val < 6*(w+1)+2*N.size at this; omega⟩

def q1ScalarRitzMatrixProgram (N B d b : ℕ) : BooleanDAGWord (q1ScalarRitzPrefixWidth N B+4) (b+6) :=
  q1ScalarRitzThresholdProgram N.size (q1ScalarRitzScalarWidth N B) (q1ScalarRitzPrecision N B) b d

def q1ScalarRitzInput (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) (i k : Fin 2 × Fin 2) : Reg (q1ScalarRitzPrefixWidth N B+4) :=
  q1TailInput (q1ScalarRitzPrefixWidth N B) (q1ScalarRitzAnglePrefix N j l B) (q1FormedEntryBits i k)

noncomputable def q1ScalarRitzMatrixFrame (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Matrix (Reg (q1ComputedMeanWires (q1ScalarRitzMatrixProgram N B d b))) (Fin 2 × Fin 2) ℂ :=
  q1TailMatrixFrame (q1ScalarRitzPrefixWidth N B) (b+6) (q1ScalarRitzMatrixProgram N B d b) (q1ScalarRitzAnglePrefix N j l B)
noncomputable def q1ScalarRitzMatrixSteps (N B d b : ℕ) :
    List (ReflectionGate (q1ComputedMeanWires (q1ScalarRitzMatrixProgram N B d b))) :=
  q1TailMatrixSteps (q1ScalarRitzPrefixWidth N B) (b+6) (q1ScalarRitzMatrixProgram N B d b)

def q1ScalarRitzMatrixNodeBound (N B d b : ℕ) : ℕ :=
  let q := q1ScalarRitzPrecision N B
  let w := q1ScalarRitzScalarWidth N B
  let s := w+q+d+1
  let V := b+d+260*s+6
  144128*(32*s+1)^2+1+40*V^2+68*V+242*(65*s)^2+954*(65*s)+22*(32*s)^2+33*(32*s)+6*N.size+821

end QuantumAlgorithmResearch.RitzQuantumAccess

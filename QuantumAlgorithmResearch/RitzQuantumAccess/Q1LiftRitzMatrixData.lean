import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiftThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RitzMatrixData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Ritz access with actual L/K production inside the shared graph

The boundary supplies only four original scalar words, nine inverse words and
frequency. Lift coefficients and their denominator are produced inside the
actual threshold graph; no entry-dependent initial coefficient table is used.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

def q1LiftRitzPrecision (N B : ℕ) : ℕ := 2*N.size+B+7
def q1LiftRitzScalarWidth (N B : ℕ) : ℕ := q1LiftRitzPrecision N B+2

def q1LiftRitzScalarInput (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Reg (4*(q1LiftRitzScalarWidth N B+1)) :=
  let q := q1LiftRitzPrecision N B
  let w := q1LiftRitzScalarWidth N B
  let z : Fin 4 → ℤ := ![q1AngleTNumerator N j q q q q,q1AngleTNumerator N l q q q q,
    q1AngleRNumerator N j q q q q q,q1AngleRNumerator N l q q q q q]
  fun h =>
    let s : Fin 4 := ⟨h.val/(w+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr h.isLt⟩
    let t : Fin (w+1) := ⟨h.val%(w+1),Nat.mod_lt _ (by omega)⟩
    (Fin.snoc (booleanWordEncode w (z s).natAbs) (decide (z s<0)) : Reg (w+1)) t

def q1LiftRitzWInput (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) :
    Reg (9*(q1LiftThresholdWordWidth (q1LiftRitzScalarWidth N B) (q1LiftRitzPrecision N B) d+1)) :=
  let v := q1LiftThresholdWordWidth (q1LiftRitzScalarWidth N B) (q1LiftRitzPrecision N B) d
  let P := q1AnglePipelineInverseScan N j l B d
  fun h =>
    let s : Fin 9 := ⟨h.val/(v+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr h.isLt⟩
    let t : Fin (v+1) := ⟨h.val%(v+1),Nat.mod_lt _ (by omega)⟩
    let z := P.entries ⟨s.val/3,by have := s.isLt; omega⟩ ⟨s.val%3,Nat.mod_lt _ (by omega)⟩
    (Fin.snoc (booleanWordEncode v z.natAbs) (decide (z<0)) : Reg (v+1)) t

def q1LiftRitzPrefixWidth (N B d : ℕ) : ℕ :=
  4*(q1LiftRitzScalarWidth N B+1)+
    9*(q1LiftThresholdWordWidth (q1LiftRitzScalarWidth N B) (q1LiftRitzPrecision N B) d+1)+2*N.size

def q1LiftRitzPrefix (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) : Reg (q1LiftRitzPrefixWidth N B d) :=
  let w := q1LiftRitzScalarWidth N B
  let v := q1LiftThresholdWordWidth w (q1LiftRitzPrecision N B) d
  fun h => if hh : h.val < 4*(w+1) then q1LiftRitzScalarInput N j l B ⟨h.val,hh⟩
    else if hk : h.val < 4*(w+1)+9*(v+1) then q1LiftRitzWInput N j l B d ⟨h.val-4*(w+1),by change _ < 9*(v+1); omega⟩
    else booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)
      ⟨h.val-(4*(w+1)+9*(v+1)),by have ht := h.isLt; change h.val < 4*(w+1)+9*(v+1)+2*N.size at ht; omega⟩

def q1LiftRitzProgram (N B d b : ℕ) : BooleanDAGWord (q1LiftRitzPrefixWidth N B d+4) (b+6) :=
  q1LiftThresholdProgram N.size (q1LiftRitzScalarWidth N B) (q1LiftRitzPrecision N B) b d

def q1LiftRitzInput (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) (i k : Fin 2 × Fin 2) :
    Reg (q1LiftRitzPrefixWidth N B d+4) :=
  q1TailInput (q1LiftRitzPrefixWidth N B d) (q1LiftRitzPrefix N j l B d) (q1FormedEntryBits i k)

noncomputable def q1LiftRitzMatrixFrame (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Matrix (Reg (q1ComputedMeanWires (q1LiftRitzProgram N B d b))) (Fin 2 × Fin 2) ℂ :=
  q1TailMatrixFrame (q1LiftRitzPrefixWidth N B d) (b+6) (q1LiftRitzProgram N B d b) (q1LiftRitzPrefix N j l B d)
noncomputable def q1LiftRitzMatrixSteps (N B d b : ℕ) :
    List (ReflectionGate (q1ComputedMeanWires (q1LiftRitzProgram N B d b))) :=
  q1TailMatrixSteps (q1LiftRitzPrefixWidth N B d) (b+6) (q1LiftRitzProgram N B d b)

end QuantumAlgorithmResearch.RitzQuantumAccess

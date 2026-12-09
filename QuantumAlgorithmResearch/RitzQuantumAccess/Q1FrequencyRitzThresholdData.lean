import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosWordData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosRitzInputData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Two raw frequency words produce cosine, scalar and Ritz threshold work.
The input contains only the frequencies and four entry bits. All intermediate
words remain actual selectors, including either physical representation of zero. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram q1CosScalarThresholdProgram

def q1FrequencyRitzInputWidth (n : ℕ) : ℕ := 2*n+4
def q1FrequencyRitzRawFrequency (n : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) : Reg (2*n) :=
  fun j => x ⟨j.val,by have := j.isLt; dsimp only [q1FrequencyRitzInputWidth]; omega⟩
def q1FrequencyRitzRawEntry (n : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) : Reg 4 :=
  fun j => x ⟨2*n+j.val,by have := j.isLt; dsimp only [q1FrequencyRitzInputWidth]; omega⟩
def q1FrequencyRitzFrequency (n : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) (s : Fin 2) : Reg n :=
  fun j => x ⟨s.val*n+j.val,by have := s.isLt; have := j.isLt; dsimp only [q1FrequencyRitzInputWidth]; nlinarith⟩
def q1FrequencyRitzPrefix0 (N n q : ℕ) : BooleanDAGWord (q1FrequencyRitzInputWidth n) (q+2) :=
  booleanDAGAppendWord (.nil : BooleanDAG (q1FrequencyRitzInputWidth n) 0)
    (fun j => ⟨j.val,by have := j.isLt; dsimp only [q1FrequencyRitzInputWidth]; omega⟩)
    (q1CosWordProgram N n q)
def q1FrequencyRitzPrefix (N n q : ℕ) : BooleanDAGWord (q1FrequencyRitzInputWidth n) (q+2) :=
  booleanDAGAppendWord (q1FrequencyRitzPrefix0 N n q).graph
    (fun j => ⟨n+j.val,by have := j.isLt; dsimp only [q1FrequencyRitzInputWidth]; omega⟩)
    (q1CosWordProgram N n q)
attribute [local irreducible] q1FrequencyRitzPrefix0 q1FrequencyRitzPrefix

def q1FrequencyRitzSource (N n q : ℕ) : Fin (q1CosScalarInputWidth n (q+1)) →
    Fin (q1FrequencyRitzInputWidth n+(q1FrequencyRitzPrefix N n q).nodes) :=
  let p := q1FrequencyRitzPrefix N n q
  fun j => if h0 : j.val<q+2 then
    Fin.castLE (by unfold q1FrequencyRitzPrefix; dsimp only [booleanDAGAppendWord]; omega)
      ((q1FrequencyRitzPrefix0 N n q).output ⟨j.val,h0⟩)
  else if h1 : j.val<2*(q+2) then p.output ⟨j.val-(q+2),by omega⟩
  else ⟨j.val-2*(q+2),by
    have := j.isLt
    dsimp only [q1CosScalarInputWidth,q1FrequencyRitzInputWidth] at *
    omega⟩
def q1FrequencyRitzThresholdProgram (N n q b d : ℕ) : BooleanDAGWord (q1FrequencyRitzInputWidth n) (b+6) :=
  booleanDAGAppendWord (q1FrequencyRitzPrefix N n q).graph (q1FrequencyRitzSource N n q)
    (q1CosScalarThresholdProgram n (q+1) q b d)
attribute [local irreducible] q1FrequencyRitzThresholdProgram

def q1FrequencyRitzIntermediateInput (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    Reg (q1CosScalarInputWidth n (q+1)) :=
  fun j => booleanDAGValue (q1FrequencyRitzPrefix N n q).graph x (q1FrequencyRitzSource N n q j)
def q1FrequencyRitzScalarInput (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    Reg (q1ScalarRitzInputWidth n (q1CosScalarWidth (q+1) q)) :=
  q1CosScalarIntermediateInput n (q+1) q (q1FrequencyRitzIntermediateInput N n q x)
def q1FrequencyRitzThresholdResult (N n q b d : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) : Reg (b+6) :=
  let p := q1FrequencyRitzThresholdProgram N n q b d
  fun j => booleanDAGValue p.graph x (p.output j)
def q1FrequencyRitzNodeBound (N n q b d : ℕ) : ℕ :=
  2*q1CosWordNodeBound N n q+q1CosScalarNodeBound n (q+1) q b d

def q1FrequencyRitzInput (N : ℕ) (j l : Fin N) (i k : Fin 2 × Fin 2) : Reg (q1FrequencyRitzInputWidth N.size) :=
  q1TailInput (2*N.size)
    (booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val))
    (q1FormedEntryBits i k)

end QuantumAlgorithmResearch.RitzQuantumAccess

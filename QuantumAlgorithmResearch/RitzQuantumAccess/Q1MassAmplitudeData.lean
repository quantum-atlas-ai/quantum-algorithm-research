import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenEntryData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGRootData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual positive mass-amplitude arithmetic data.
Correctness, error, and resources are separate obligations.
No full coordinate transport or composed D/J access is defined here. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram q1NodalGreenEntryPrefix

noncomputable def q1MassAmplitude (N : ℕ) (k : Fin N × Fin N)
    (e : Fin 2 × Fin 2) : ℝ :=
  Real.sqrt ((2+q1NodalSignedCos (q1AliasCos N k.1) e.1)*
    (2+q1NodalSignedCos (q1AliasCos N k.2) e.2)) / 3

def q1MassAmplitudePrecision (p : ℕ) : ℕ := p+8
def q1MassAmplitudeRootBits (p : ℕ) : ℕ := p+3
def q1MassAmplitudeThresholdBits (p : ℕ) : ℕ := p+4

def q1MassAmplitudeNumeratorExpr (q : ℕ) : Q1NodalGreenExpr :=
  .mul (.add (.pow2 (q+1)) q1NodalGreenExprX)
    (.add (.pow2 (q+1)) q1NodalGreenExprY)

def q1MassAmplitudeRootWidth (p : ℕ) : ℕ :=
  booleanSignedExprWidth (q1MassAmplitudePrecision p+1)
    (q1MassAmplitudeNumeratorExpr (q1MassAmplitudePrecision p))

def q1MassAmplitudeNumeratorProgram (N p : ℕ) :
    BooleanDAGWord (q1NodalGreenInputWidth N.size) (q1MassAmplitudeRootWidth p+1) :=
  let q := q1MassAmplitudePrecision p
  let P := q1NodalGreenEntryPrefix N N.size q
  booleanDAGAppendWord P.graph (q1NodalGreenEntryExprSource N N.size q)
    (booleanSignedExprProgram (q+1) (q1MassAmplitudeNumeratorExpr q))

attribute [local irreducible] q1MassAmplitudeNumeratorProgram

attribute [local irreducible] q1MassAmplitudeRootWidth q1MassAmplitudeNumeratorExpr

def q1MassAmplitudeRootSource (N p : ℕ) :
    Fin (2*q1MassAmplitudeRootWidth p) →
      Fin (q1NodalGreenInputWidth N.size+(q1MassAmplitudeNumeratorProgram N p).nodes) :=
  let q := q1MassAmplitudePrecision p
  let w := q1MassAmplitudeRootWidth p
  let P := q1MassAmplitudeNumeratorProgram N p
  let one : Fin (q1NodalGreenInputWidth N.size+P.nodes) := Fin.castLE (by
    dsimp only [P]
    unfold q1MassAmplitudeNumeratorProgram
    change q1NodalGreenInputWidth N.size+(q1NodalGreenEntryPrefix N N.size q).nodes ≤
      q1NodalGreenInputWidth N.size+((q1NodalGreenEntryPrefix N N.size q).nodes+
        (booleanSignedExprProgram (q+1) (q1MassAmplitudeNumeratorExpr q)).nodes)
    omega) (q1NodalGreenEntryOne N N.size q)
  fun i =>
    if hi : i.val<w then P.output (Fin.castSucc ⟨i.val,hi⟩)
    else if booleanWordEncode w (9*2^(2*q)) ⟨i.val-w,by have := i.isLt; omega⟩
      then one else P.zero

def q1MassAmplitudeRootProgram (N p : ℕ) :
    BooleanDAGWord (q1NodalGreenInputWidth N.size) (q1MassAmplitudeRootBits p) :=
  booleanDAGAppendWord (q1MassAmplitudeNumeratorProgram N p).graph
    (q1MassAmplitudeRootSource N p)
    (booleanRootProgram (q1MassAmplitudeRootWidth p) (q1MassAmplitudeRootBits p))

attribute [local irreducible] q1MassAmplitudeRootProgram

/-- A real true top bit, then the root's reversed low bits. Root=1 is approached
from below: no endpoint overflow and no invocation of a numerical oracle. -/
def q1MassAmplitudeProgram (N p : ℕ) :
    BooleanDAGWord (q1NodalGreenInputWidth N.size) (q1MassAmplitudeThresholdBits p) :=
  let k := q1MassAmplitudeRootBits p
  let P : BooleanDAGWord (q1NodalGreenInputWidth N.size) k := q1MassAmplitudeRootProgram N p
  let lift : Fin (q1NodalGreenInputWidth N.size+P.nodes) →
      Fin (q1NodalGreenInputWidth N.size+(P.nodes+1)) := Fin.castLE (by omega)
  ⟨P.nodes+1,P.graph.snoc (.constant true),
    (fun j => if hj : j.val=0 then ⟨q1NodalGreenInputWidth N.size+P.nodes,by omega⟩
      else lift (P.output ⟨k-j.val,by
        have h := j.isLt
        dsimp only [q1MassAmplitudeThresholdBits] at h
        dsimp only [k,q1MassAmplitudeRootBits]
        omega⟩)),lift P.zero⟩

def q1MassAmplitudeResult (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) :
    Reg (q1MassAmplitudeThresholdBits p) :=
  let P := q1MassAmplitudeProgram N p
  fun j => booleanDAGValue P.graph x (P.output j)

def q1MassAmplitudeNodeBound (N p : ℕ) : ℕ :=
  let q := q1MassAmplitudePrecision p
  let k := q1MassAmplitudeRootBits p
  let w := q1MassAmplitudeRootWidth p
  2*q1CosWordNodeBound N N.size q+6*N.size+9+
    booleanSignedExprBudget (q+1) (q1MassAmplitudeNumeratorExpr q)+
    (2+128*k*(w+k+1)^2)+1

def q1MassAmplitudeRawNumerator (N p : ℕ)
    (x : Reg (q1NodalGreenInputWidth N.size)) : ℤ :=
  let q := q1MassAmplitudePrecision p
  let P := q1NodalGreenEntryPrefix N N.size q
  let z : Reg (6*(q+2)) := fun i =>
    booleanDAGValue P.graph x (q1NodalGreenEntryExprSource N N.size q i)
  booleanSignedExprEval (booleanSignedExprInputValue (q+1) z)
    (q1MassAmplitudeNumeratorExpr q)

def q1MassAmplitudeInteger (N p : ℕ)
    (x : Reg (q1NodalGreenInputWidth N.size)) : ℕ :=
  booleanRootApprox (q1MassAmplitudeRawNumerator N p x).natAbs
    (9*2^(2*q1MassAmplitudePrecision p)) (q1MassAmplitudeRootBits p)

def q1MassAmplitudeWord (k K : ℕ) : Reg (k+1) := fun j =>
  if hj : j.val=0 then true else
    booleanWordEncode k K ⟨k-j.val,by have := j.isLt; omega⟩

end QuantumAlgorithmResearch.RitzQuantumAccess

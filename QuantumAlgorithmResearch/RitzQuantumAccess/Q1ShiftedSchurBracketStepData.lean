import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosWordData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpressionData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG
import Mathlib.Tactic.Linarith
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual shared BooleanDAG for one bracket step. Arithmetic readback is proved in the
companion Value/Expression/Compare/Mux modules; the resource and raw basis statements below
refer to this same graph.
Input/output: [signed w0, signed w2, unsigned lo, unsigned hi], LSB first.
Signed words have w magnitude bits followed by one sign bit. Endpoints have b
bits. The input is never overwritten, and the same framing is copied out.
No supplied midpoint, cosine, comparison bit or arithmetic value is an input.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram booleanSignedExprProgram

def inputWidth (w b : ℕ) : ℕ := 2*(w+1)+2*b

/-- Append an actual kernel, retaining selectors for all previous values.
The false selector comes from the initial actual constant node. -/
def appendKeep {M O m o : ℕ} (p : BooleanDAGWord M O)
    (r : Fin m → Fin (M+p.nodes)) (h : BooleanDAGWord m o) :
    BooleanDAGWord M (O+o) :=
  let u := booleanDAGAppendWord p.graph r h
  ⟨u.nodes,u.graph,
    (fun j => if hj : j.val<O then
      Fin.castLE (by change M+p.nodes≤M+(p.nodes+h.nodes); omega) (p.output ⟨j.val,hj⟩)
      else u.output ⟨j.val-O,by have := j.isLt; omega⟩),
    Fin.castLE (by change M+p.nodes≤M+(p.nodes+h.nodes); omega) p.zero⟩

def initial (w b : ℕ) : BooleanDAGWord (inputWidth w b) (inputWidth w b) :=
  let M := inputWidth w b
  ⟨1,.snoc .nil (.constant false),
    (fun j => ⟨j.val,by have := j.isLt; omega⟩),⟨M,by omega⟩⟩

def adderWord (b : ℕ) : BooleanDAGWord (2*b) (b+1) :=
  ⟨5*b+1,booleanWordAdderDAG b,booleanWordAdderSelect b,⟨2*b,by omega⟩⟩

def sum (w b : ℕ) :
    BooleanDAGWord (inputWidth w b) (inputWidth w b+(b+1)) :=
  let p := initial w b
  appendKeep p
    (fun j => ⟨2*(w+1)+j.val,by
      have := j.isLt
      change 2*(w+1)+j.val< inputWidth w b+1
      unfold inputWidth
      omega⟩) (adderWord b)

/-- Midpoint bit j is the ACTUAL full-carry sum bit j+1. Every extra input
bit of the native cosine word is explicitly the actual false selector. -/
def cosineSource (w b _qe : ℕ) :
    Fin (2^b).size → Fin (inputWidth w b+(sum w b).nodes) :=
  let p := sum w b
  fun j => if hj : j.val<b then
    p.output ⟨inputWidth w b+j.val+1,by omega⟩ else p.zero

def withCosine (w b qe : ℕ) :
    BooleanDAGWord (inputWidth w b) (inputWidth w b+(b+1)+(qe+2)) :=
  appendKeep (sum w b) (cosineSource w b qe)
    (q1CosWordProgram (2^b) (2^b).size qe)

def arithmeticWidth (w qe : ℕ) : ℕ := max w (qe+1)

/-- E=A^2*(2*w0+w2)-2^(2*qe)*(2*w0), with full precision at every node. -/
def differenceExpr (qe : ℕ) : BooleanSignedExpr 3 :=
  let twiceW0 : BooleanSignedExpr 3 := .shift (.input 0) 1
  .add (.mul (.mul (.input 2) (.input 2)) (.add twiceW0 (.input 1)))
    (.neg (.shift twiceW0 (2*qe)))

def expressionWidth (w qe : ℕ) : ℕ :=
  booleanSignedExprWidth (arithmeticWidth w qe) (differenceExpr qe)

def weightWord (w b qe : ℕ) (slot : Fin 2) :
    Fin (w+1) → Fin (inputWidth w b+(withCosine w b qe).nodes) :=
  fun j => (withCosine w b qe).output ⟨slot.val*(w+1)+j.val,by
    have hs := slot.isLt
    have hj := j.isLt
    unfold inputWidth
    nlinarith⟩

def cosineWord (w b qe : ℕ) :
    Fin (qe+2) → Fin (inputWidth w b+(withCosine w b qe).nodes) :=
  fun j => (withCosine w b qe).output
    ⟨inputWidth w b+(b+1)+j.val,by have := j.isLt; omega⟩

def expressionSource (w b qe : ℕ) :
    Fin (3*(arithmeticWidth w qe+1)) →
      Fin (inputWidth w b+(withCosine w b qe).nodes) :=
  let p := withCosine w b qe
  let v := arithmeticWidth w qe
  let a := booleanSignedWordPadTo w v (Nat.le_max_left _ _) p.zero (weightWord w b qe 0)
  let c := booleanSignedWordPadTo w v (Nat.le_max_left _ _) p.zero (weightWord w b qe 1)
  let z := booleanSignedWordPadTo (qe+1) v (Nat.le_max_right _ _) p.zero (cosineWord w b qe)
  fun j => if hj : j.val<v+1 then a ⟨j.val,hj⟩
    else if hk : j.val<2*(v+1) then c ⟨j.val-(v+1),by omega⟩
    else z ⟨j.val-2*(v+1),by have := j.isLt; omega⟩

def withDifference (w b qe : ℕ) :
    BooleanDAGWord (inputWidth w b)
      (inputWidth w b+(b+1)+(qe+2)+(expressionWidth w qe+1)) :=
  appendKeep (withCosine w b qe) (expressionSource w b qe)
    (booleanSignedExprProgram (arithmeticWidth w qe) (differenceExpr qe))

def beforeDifference (w b qe : ℕ) : ℕ := inputWidth w b+(b+1)+(qe+2)

/-- Existing exact OR-reduction kernel tests E's MAGNITUDE. It ignores the
first half of its input tuple; those unused inputs are explicitly false. -/
def nonzeroSource (w b qe : ℕ) :
    Fin (2*expressionWidth w qe) →
      Fin (inputWidth w b+(withDifference w b qe).nodes) :=
  let p := withDifference w b qe
  let v := expressionWidth w qe
  fun j => if hj : j.val<v then p.zero
    else p.output ⟨beforeDifference w b qe+(j.val-v),by
      have := j.isLt
      unfold beforeDifference
      omega⟩

def withNonzero (w b qe : ℕ) :
    BooleanDAGWord (inputWidth w b)
      (beforeDifference w b qe+(expressionWidth w qe+1)+1) :=
  appendKeep (withDifference w b qe) (nonzeroSource w b qe)
    (q1CosWordNonzeroKernel (expressionWidth w qe))

/-- keepLower = NOT (negative AND nonzero). Negative zero is accepted as zero,
so this comparison is correct for ALL signed input words, not just positives. -/
def nonnegativeKernel : BooleanDAGWord 2 1 :=
  ⟨3,((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.snoc .nil (.constant false)).snoc (.conj ⟨0,by omega⟩ ⟨1,by omega⟩)).snoc
    (.neg ⟨3,by omega⟩),(fun _ => ⟨4,by omega⟩),⟨2,by omega⟩⟩

def withKeep (w b qe : ℕ) :
    BooleanDAGWord (inputWidth w b)
      (beforeDifference w b qe+(expressionWidth w qe+1)+1+1) :=
  let p := withNonzero w b qe
  appendKeep p
    (fun j => if j.val=0 then
      p.output ⟨beforeDifference w b qe+expressionWidth w qe,by omega⟩
      else p.output ⟨beforeDifference w b qe+(expressionWidth w qe+1),by omega⟩)
    nonnegativeKernel

def beforeMux (w b qe : ℕ) : ℕ :=
  beforeDifference w b qe+(expressionWidth w qe+1)+1+1

def muxWord (b : ℕ) : BooleanDAGWord (2*b+1) b :=
  -- Add one false node before the existing mux so its zero selector is genuine.
  let g : BooleanDAG (2*b+1) 1 := .snoc .nil (.constant false)
  let r : Fin (2*b+1) → Fin (2*b+1+1) := fun j => ⟨j.val,by have := j.isLt; omega⟩
  ⟨1+3*b,booleanDAGSplice g r (booleanWordMuxDAG b),
    (fun j => booleanSpliceSource r (booleanWordMuxSelect b j)),⟨2*b+1,by omega⟩⟩

def lowerSource (w b qe : ℕ) :
    Fin (2*b+1) → Fin (inputWidth w b+(withKeep w b qe).nodes) :=
  let p := withKeep w b qe
  fun j => if hj : j.val<b then
    p.output ⟨inputWidth w b+j.val+1,by dsimp only [beforeDifference,inputWidth]; omega⟩
    else if hk : j.val<2*b then
      p.output ⟨2*(w+1)+(j.val-b),by dsimp only [beforeDifference,inputWidth]; omega⟩
    else p.output ⟨beforeMux w b qe-1,by unfold beforeMux; omega⟩

def withLower (w b qe : ℕ) :
    BooleanDAGWord (inputWidth w b) (beforeMux w b qe+b) :=
  appendKeep (withKeep w b qe) (lowerSource w b qe) (muxWord b)

def upperSource (w b qe : ℕ) :
    Fin (2*b+1) → Fin (inputWidth w b+(withLower w b qe).nodes) :=
  let p := withLower w b qe
  fun j => if hj : j.val<b then
    p.output ⟨2*(w+1)+b+j.val,by dsimp only [beforeMux,beforeDifference,inputWidth]; omega⟩
    else if hk : j.val<2*b then
      p.output ⟨inputWidth w b+(j.val-b)+1,by dsimp only [beforeMux,beforeDifference,inputWidth]; omega⟩
    else p.output ⟨beforeMux w b qe-1,by unfold beforeMux; omega⟩

def withUpper (w b qe : ℕ) :
    BooleanDAGWord (inputWidth w b) (beforeMux w b qe+b+b) :=
  appendKeep (withLower w b qe) (upperSource w b qe) (muxWord b)

/-- Actual graph, same input/output frame. For keep=true the outputs are
(w0,w2,mid,hi); for keep=false they are (w0,w2,lo,mid). -/
def program (w b qe : ℕ) :
    BooleanDAGWord (inputWidth w b) (inputWidth w b) :=
  let p := withUpper w b qe
  ⟨p.nodes,p.graph,(fun j => if hj : j.val<2*(w+1) then
    p.output ⟨j.val,by dsimp only [beforeMux,beforeDifference,inputWidth]; omega⟩
    else p.output ⟨beforeMux w b qe+(j.val-2*(w+1)),by
      have := j.isLt
      unfold inputWidth at this
      omega⟩),p.zero⟩

def result (w b qe : ℕ) (x : Reg (inputWidth w b)) : Reg (inputWidth w b) :=
  let p := program w b qe
  fun j => booleanDAGValue p.graph x (p.output j)

/-- Exact actual node count, keeping the existing producer node counts literal.
No unproved arithmetic asymptotic is used here. -/
theorem nodes (w b qe : ℕ) :
    (program w b qe).nodes =
      (q1CosWordProgram (2^b) (2^b).size qe).nodes+
      (booleanSignedExprProgram (arithmeticWidth w qe) (differenceExpr qe)).nodes+
      3*expressionWidth w qe+11*b+8 := by
  simp only [program,withUpper,withLower,withKeep,withNonzero,withDifference,
    withCosine,sum,initial,adderWord,appendKeep,booleanDAGAppendWord,
    q1CosWordNonzeroKernel,nonnegativeKernel,muxWord]
  omega

/-- Actual local gate compiler contract for this SAME graph and SAME outputs.
Arithmetic readback is proved separately for these same graph outputs. -/
theorem resources (w b qe : ℕ) :
    let p := program w b qe
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧ gs.length ≤ 30*p.nodes+inputWidth w b ∧
      QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length := by
  exact boolean_dag_resources (program w b qe).graph (program w b qe).output

theorem basis (w b qe : ℕ) (x y : Reg (inputWidth w b)) :
    let M := inputWidth w b
    let p := program w b qe
    Run (1 : Matrix (Reg (M+p.nodes+M)) (Reg (M+p.nodes+M)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes M x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes M x (fun j => y j ^^ result w b qe x j)) := by
  exact boolean_dag_basis (program w b qe).graph (program w b qe).output x y

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep

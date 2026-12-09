import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedLowWordData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TaylorStepData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! A shared fraction-free Taylor loop with fixed retained-word width.
Each round appends one actual arithmetic graph. Low-word selection is justified
by the original work-bit bound in the correctness proof, never by an input promise. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
attribute [local irreducible] q1TaylorStepProgram

def q1TaylorLoopWidth (w D n : ℕ) : ℕ := (n+1)*(2*w+D.size+(n+1).size+2)+1
private theorem tl_width (w D n : ℕ) : w≤q1TaylorLoopWidth w D n := by
  have h : 2*w+D.size+(n+1).size+2 ≤ (n+1)*(2*w+D.size+(n+1).size+2) :=
    Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [q1TaylorLoopWidth]
  omega

structure Q1TaylorLoopState (w W : ℕ) where
  nodes : ℕ
  graph : BooleanDAG (2*(w+1)) nodes
  output : Fin (5*(W+1)) → Fin (2*(w+1)+nodes)
  zero : Fin (2*(w+1)+nodes)
  one : Fin (2*(w+1)+nodes)

def q1TaylorLoopStart (w W : ℕ) : Q1TaylorLoopState w W :=
  ⟨2,((.nil : BooleanDAG (2*(w+1)) 0).snoc (.constant false)).snoc (.constant true),
    (fun k => if k.val=0 ∨ k.val=4*(W+1) then ⟨2*(w+1)+1,by omega⟩ else ⟨2*(w+1),by omega⟩),
    ⟨2*(w+1),by omega⟩,⟨2*(w+1)+1,by omega⟩⟩
def q1TaylorLoopSource (w W : ℕ) (hW : w≤W) (p : Q1TaylorLoopState w W) :
    Fin (7*(W+1)) → Fin (2*(w+1)+p.nodes) := fun k =>
  if hk : k.val<2*(W+1) then
    let s := k.val/(W+1)
    let t := k.val%(W+1)
    have hs : s<2 := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<W+1)).mpr
      nlinarith
    let a : Fin (w+1) → Fin (2*(w+1)+p.nodes) := fun l => ⟨s*(w+1)+l.val,by have := l.isLt; nlinarith⟩
    booleanSignedWordPadTo w W hW p.zero a ⟨t,Nat.mod_lt _ (by omega)⟩
  else p.output ⟨k.val-2*(W+1),by have := k.isLt; omega⟩

def q1TaylorLoopRound (w D n i : ℕ) (p : Q1TaylorLoopState w (q1TaylorLoopWidth w D n)) :
    Q1TaylorLoopState w (q1TaylorLoopWidth w D n) :=
  let W := q1TaylorLoopWidth w D n
  let h := q1TaylorStepProgram W D i
  let U := q1TaylorStepWidth W D i
  let source := q1TaylorLoopSource w W (tl_width w D n) p
  let u := booleanDAGAppendWord p.graph source h
  let low (s : Fin 5) : Fin (W+1) → Fin (2*(w+1)+u.nodes) :=
    booleanSignedWordLow U W (by dsimp [U,q1TaylorStepWidth,q1TaylorStepOperandWidth]; omega)
      (fun k => u.output ⟨s.val*(U+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩)
  let lift : Fin (2*(w+1)+p.nodes) → Fin (2*(w+1)+u.nodes) :=
    Fin.castLE (by change 2*(w+1)+p.nodes ≤ 2*(w+1)+(p.nodes+h.nodes); omega)
  ⟨u.nodes,u.graph,
    (fun k => low ⟨k.val/(W+1),by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<W+1)).mpr
      have := k.isLt
      nlinarith⟩ ⟨k.val%(W+1),Nat.mod_lt _ (by omega)⟩),lift p.zero,lift p.one⟩

def q1TaylorLoopPrefix (w D n : ℕ) : ℕ → Q1TaylorLoopState w (q1TaylorLoopWidth w D n)
  | 0 => q1TaylorLoopStart w (q1TaylorLoopWidth w D n)
  | i+1 => q1TaylorLoopRound w D n i (q1TaylorLoopPrefix w D n i)
def q1TaylorLoopProgram (w D n : ℕ) : BooleanDAGWord (2*(w+1)) (5*(q1TaylorLoopWidth w D n+1)) :=
  let p := q1TaylorLoopPrefix w D n n
  ⟨p.nodes,p.graph,p.output,p.zero⟩
def q1TaylorLoopResult (w D n : ℕ) (x : Reg (2*(w+1))) : Reg (5*(q1TaylorLoopWidth w D n+1)) :=
  let P := q1TaylorLoopProgram w D n
  fun k => booleanDAGValue P.graph x (P.output k)
def q1TaylorLoopValue (w D n : ℕ) (x : Reg (2*(w+1))) (s : Fin 5) : ℤ :=
  let W := q1TaylorLoopWidth w D n
  let a : Reg (W+1) := fun k => q1TaylorLoopResult w D n x ⟨s.val*(W+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩
  booleanWordSignedValue W (fun k => a k.castSucc) (a (Fin.last W))
def q1TaylorLoopInput (w : ℕ) (x : Reg (2*(w+1))) : GaussianDyadicScalar :=
  (booleanSignedExprInputValue w x 0,booleanSignedExprInputValue w x 1)
def q1TaylorLoopExpected (x : GaussianDyadicScalar) (D n : ℕ) : Fin 5 → ℤ :=
  let r := gaussianExpIntegerRun x D n
  ![r.power.1,r.power.2,r.numerator.1,r.numerator.2,(r.denominator:ℤ)]
def q1TaylorLoopNodeBound (w D n : ℕ) : ℕ :=
  let W := q1TaylorLoopWidth w D n
  2+n*(2048*(2*W+5)^2+3)

end QuantumAlgorithmResearch.RitzQuantumAccess

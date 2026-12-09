import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TaylorLoopData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual B=8 integer exponential real output after the shared Taylor loop.
Five restoration squares are a fixed expression, not a variable-count resource claim.
All raw input words have exact integer-backend semantics; analytic magnitude bounds
belong to the original approximation theorem. Classical description construction is separate. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
attribute [local irreducible] q1TaylorLoopProgram booleanSignedExprProgram

def q1FixedSquareExpr : ℕ → Fin 3 → BooleanSignedExpr 3
  | 0,s => .input s
  | h+1,s =>
    let r := q1FixedSquareExpr h 0
    let i := q1FixedSquareExpr h 1
    let d := q1FixedSquareExpr h 2
    if s=0 then .add (.mul r r) (.neg (.mul i i))
    else if s=1 then .add (.mul r i) (.mul i r)
    else .mul d d
def q1FixedExpRealExpr (b : ℕ) : BooleanSignedExpr 3 :=
  .ratio (.shift (q1FixedSquareExpr 5 0) b) (q1FixedSquareExpr 5 2)
def q1FixedExpScale (a : ℕ) : ℕ := 2^(a+5)
def q1FixedExpTerms (b : ℕ) : ℕ := gaussianExpTerms 8 (b+2)
def q1FixedExpLoopWidth (w a b : ℕ) : ℕ :=
  q1TaylorLoopWidth w (q1FixedExpScale a) (q1FixedExpTerms b)
def q1FixedExpWordWidth (w a b : ℕ) : ℕ :=
  booleanSignedExprWidth (q1FixedExpLoopWidth w a b) (q1FixedExpRealExpr b)
def q1FixedExpWidthBound (w a b : ℕ) : ℕ := 32*q1FixedExpLoopWidth w a b+b+33

def q1FixedExpSource (w a b : ℕ) :
    Fin (3*(q1FixedExpLoopWidth w a b+1)) →
      Fin (2*(w+1)+(q1TaylorLoopProgram w (q1FixedExpScale a) (q1FixedExpTerms b)).nodes) :=
  let W := q1FixedExpLoopWidth w a b
  let p := q1TaylorLoopProgram w (q1FixedExpScale a) (q1FixedExpTerms b)
  fun k => p.output ⟨2*(W+1)+k.val,by change 2*(W+1)+k.val<5*(W+1); have := k.isLt; omega⟩
def q1FixedExpWordProgram (w a b : ℕ) : BooleanDAGWord (2*(w+1)) (q1FixedExpWordWidth w a b+1) :=
  let p := q1TaylorLoopProgram w (q1FixedExpScale a) (q1FixedExpTerms b)
  let h := booleanSignedExprProgram (q1FixedExpLoopWidth w a b) (q1FixedExpRealExpr b)
  let u := booleanDAGAppendWord p.graph (q1FixedExpSource w a b) h
  ⟨u.nodes,u.graph,u.output,Fin.castLE (by change 2*(w+1)+p.nodes ≤ 2*(w+1)+(p.nodes+h.nodes); omega) p.zero⟩
def q1FixedExpWordResult (w a b : ℕ) (x : Reg (2*(w+1))) : Reg (q1FixedExpWordWidth w a b+1) :=
  let P := q1FixedExpWordProgram w a b
  fun k => booleanDAGValue P.graph x (P.output k)
def q1FixedExpWordValue (w a b : ℕ) (x : Reg (2*(w+1))) : ℤ :=
  let U := q1FixedExpWordWidth w a b
  booleanWordSignedValue U (fun k => q1FixedExpWordResult w a b x k.castSucc)
    (q1FixedExpWordResult w a b x (Fin.last U))
def q1FixedExpNodeBound (w a b : ℕ) : ℕ :=
  q1TaylorLoopNodeBound w (q1FixedExpScale a) (q1FixedExpTerms b)+146112*(q1FixedExpWidthBound w a b+1)^2

end QuantumAlgorithmResearch.RitzQuantumAccess

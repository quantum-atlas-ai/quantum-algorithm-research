import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGRootData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpressionData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivisionData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSpliceData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# One raw signed cosine word produces all three dyadic Q1 scalars

Every root, quotient and scalar is produced inside the actual graph. The
original signed-word input can contain either physical encoding of zero.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] booleanWordMulProgram booleanWordSignedDivProgram booleanRootPrefix

def q1ScalarC3 : BooleanSignedExpr 1 := .add (.pow2 0) (.pow2 1)
def q1ScalarC12 : BooleanSignedExpr 1 := .add (.pow2 2) (.pow2 3)
def q1ScalarSquareExpr : BooleanSignedExpr 1 := .mul (.input 0) (.input 0)
def q1ScalarTNumExpr (b d : ℕ) : BooleanSignedExpr 1 :=
  .shift (.mul q1ScalarC3 (.add (.pow2 (2*b)) (.neg q1ScalarSquareExpr))) d
def q1ScalarTDenExpr (b : ℕ) : BooleanSignedExpr 1 :=
  .add (.pow2 (2*b)) (.shift q1ScalarSquareExpr 1)
def q1ScalarSNumExpr (b d : ℕ) : BooleanSignedExpr 1 :=
  .shift (.mul q1ScalarC12 (.add (.pow2 (2*b)) (.shift q1ScalarSquareExpr 1))) d
def q1ScalarSDenExpr (b : ℕ) : BooleanSignedExpr 1 :=
  .add (.shift (.pow2 (2*b)) 2) (.neg q1ScalarSquareExpr)
def q1ScalarRNumExpr (k d : ℕ) : BooleanSignedExpr 1 :=
  .shift (.mul q1ScalarC3 (.input 0)) (k+d)

def q1ScalarExprProgram (w : ℕ) (e : BooleanSignedExpr 1) :
    BooleanDAGWord (w+1) (booleanSignedExprWidth w e+1) :=
  booleanDAGAppendWord (.nil : BooleanDAG (w+1) 0)
    (fun j => ⟨j.val,by have := j.isLt; omega⟩) (booleanSignedExprProgram w e)

/-- The denominator sign is deliberately ignored: the original scalar scans divide by its magnitude. -/
def q1ScalarMagnitudeDivProgram (w : ℕ) : BooleanDAGWord (2*w+2) (w+3) :=
  booleanDAGAppendWord (.nil : BooleanDAG (2*w+2) 0) (fun j => j.castSucc) (booleanWordSignedDivProgram w)

def q1ScalarTWidth (w b d : ℕ) : ℕ :=
  max (booleanSignedExprWidth w (q1ScalarTNumExpr b d)) (booleanSignedExprWidth w (q1ScalarTDenExpr b))+2
def q1ScalarTProgram (w b d : ℕ) : BooleanDAGWord (w+1) (q1ScalarTWidth w b d+1) :=
  booleanSignedProgramBinary (q1ScalarExprProgram w (q1ScalarTNumExpr b d))
    (q1ScalarExprProgram w (q1ScalarTDenExpr b))
    (q1ScalarMagnitudeDivProgram (max (booleanSignedExprWidth w (q1ScalarTNumExpr b d))
      (booleanSignedExprWidth w (q1ScalarTDenExpr b))))
def q1ScalarSWidth (w b d : ℕ) : ℕ :=
  max (booleanSignedExprWidth w (q1ScalarSNumExpr b d)) (booleanSignedExprWidth w (q1ScalarSDenExpr b))+2
def q1ScalarSProgram (w b d : ℕ) : BooleanDAGWord (w+1) (q1ScalarSWidth w b d+1) :=
  booleanSignedProgramBinary (q1ScalarExprProgram w (q1ScalarSNumExpr b d))
    (q1ScalarExprProgram w (q1ScalarSDenExpr b))
    (q1ScalarMagnitudeDivProgram (max (booleanSignedExprWidth w (q1ScalarSNumExpr b d))
      (booleanSignedExprWidth w (q1ScalarSDenExpr b))))

def q1ScalarRootWidth (w b : ℕ) : ℕ := max (2*w) (2*b+3)
def q1ScalarRootStart (w : ℕ) : BooleanDAGWord (w+1) 0 :=
  ⟨2,((.nil : BooleanDAG (w+1) 0).snoc (.constant false)).snoc (.constant true),Fin.elim0,⟨w+1,by omega⟩⟩
def q1ScalarRootSquare (w : ℕ) : BooleanDAGWord (w+1) (2*w) :=
  booleanDAGAppendWord (q1ScalarRootStart w).graph
    (booleanRootPair w (fun j => ⟨j.val,by have := j.isLt; omega⟩)
      (fun j => ⟨j.val,by have := j.isLt; omega⟩)) (booleanRootMul w)
def q1ScalarRootDSelect (w b : ℕ) :
    Fin (q1ScalarRootWidth w b) → Fin (w+1+(q1ScalarRootSquare w).nodes) := fun j =>
  if j.val=2*b+2 then ⟨w+2,by change w+2 < w+1+(2+(booleanWordMulProgram w).nodes); omega⟩
  else ⟨w+1,by change w+1 < w+1+(2+(booleanWordMulProgram w).nodes); omega⟩
def q1ScalarRootSquarePad (w b : ℕ) :
    Fin (q1ScalarRootWidth w b) → Fin (w+1+(q1ScalarRootSquare w).nodes) := fun j =>
  if hj : j.val < 2*w then (q1ScalarRootSquare w).output ⟨j.val,hj⟩
  else ⟨w+1,by change w+1 < w+1+(2+(booleanWordMulProgram w).nodes); omega⟩
def q1ScalarCondSubProgram (v : ℕ) : BooleanDAGWord (2*v) (v+1) :=
  ⟨7*v+1+3*v+1,booleanWordCondSubDAG v,booleanWordCondSubSelect v,⟨2*v,by omega⟩⟩
def q1ScalarRootCompare (w b : ℕ) : BooleanDAGWord (w+1) (q1ScalarRootWidth w b+1) :=
  booleanDAGAppendWord (q1ScalarRootSquare w).graph
    (booleanRootPair (q1ScalarRootWidth w b) (q1ScalarRootDSelect w b) (q1ScalarRootSquarePad w b))
    (q1ScalarCondSubProgram (q1ScalarRootWidth w b))
def q1ScalarRootMaskSource (w b : ℕ) :
    Fin (2*q1ScalarRootWidth w b+1) → Fin (w+1+(q1ScalarRootCompare w b).nodes) :=
  let v := q1ScalarRootWidth w b
  let p := q1ScalarRootCompare w b
  let zero : Fin (w+1+p.nodes) := ⟨w+1,by
    change w+1 < w+1+(2+(booleanWordMulProgram w).nodes+(7*v+1+3*v+1)); omega⟩
  Fin.snoc (booleanRootPair v (fun j => p.output j.castSucc) (fun _ => zero)) (p.output (Fin.last v))
def q1ScalarRootInputs (w b : ℕ) : BooleanDAGWord (w+1) (2*q1ScalarRootWidth w b) :=
  let v := q1ScalarRootWidth w b
  let p := q1ScalarRootCompare w b
  let r := q1ScalarRootMaskSource w b
  let N := p.nodes+3*v
  let zero : Fin (w+1+N) := ⟨w+1,by
    change w+1 < w+1+(2+(booleanWordMulProgram w).nodes+(7*v+1+3*v+1)+3*v); omega⟩
  let one : Fin (w+1+N) := ⟨w+2,by
    change w+2 < w+1+(2+(booleanWordMulProgram w).nodes+(7*v+1+3*v+1)+3*v); omega⟩
  ⟨N,booleanDAGSplice p.graph r (booleanWordMuxDAG v),
    (fun j => if hj : j.val < v then booleanSpliceSource r (booleanWordMuxSelect v ⟨j.val,hj⟩)
      else if j.val-v=2*b+2 then one else zero),zero⟩
def q1ScalarRootRunner (w b k : ℕ) : BooleanDAGWord (w+1) k :=
  booleanDAGAppendWord (q1ScalarRootInputs w b).graph (q1ScalarRootInputs w b).output
    (booleanRootProgram (q1ScalarRootWidth w b) k)
def q1ScalarRootBaseZero (w b k : ℕ) : Fin (w+1+(q1ScalarRootRunner w b k).nodes) :=
  ⟨w+1,by
    let v := q1ScalarRootWidth w b
    change w+1 < w+1+(2+(booleanWordMulProgram w).nodes+(7*v+1+3*v+1)+3*v+
      (booleanRootProgram v k).nodes)
    omega⟩
def q1ScalarRootBaseOne (w b k : ℕ) : Fin (w+1+(q1ScalarRootRunner w b k).nodes) :=
  ⟨w+2,by
    let v := q1ScalarRootWidth w b
    change w+2 < w+1+(2+(booleanWordMulProgram w).nodes+(7*v+1+3*v+1)+3*v+
      (booleanRootProgram v k).nodes)
    omega⟩
def q1ScalarRootAddSource (w b k : ℕ) :
    Fin (2*(k+1)) → Fin (w+1+(q1ScalarRootRunner w b k).nodes) :=
  let p := q1ScalarRootRunner w b k
  booleanRootPair (k+1)
    (fun j => if hj : j.val < k then p.output ⟨j.val,hj⟩ else q1ScalarRootBaseZero w b k)
    (fun j => if j.val=0 then q1ScalarRootBaseOne w b k else q1ScalarRootBaseZero w b k)
def q1ScalarRDenWidth (b k : ℕ) : ℕ := k+2+(b+1)
def q1ScalarRDenProgram (w b k : ℕ) : BooleanDAGWord (w+1) (q1ScalarRDenWidth b k+1) :=
  let p := q1ScalarRootRunner w b k
  let r := q1ScalarRootAddSource w b k
  let N := p.nodes+(5*(k+1)+1)
  let zero : Fin (w+1+N) := Fin.castLE (by
    change w+1+p.nodes ≤ w+1+(p.nodes+(5*(k+1)+1))
    omega) (q1ScalarRootBaseZero w b k)
  let sum : Fin (k+2) → Fin (w+1+N) := fun j => booleanSpliceSource r (booleanWordAdderSelect (k+1) j)
  ⟨N,booleanDAGSplice p.graph r (booleanWordAdderDAG (k+1)),
    booleanSignedWordShift (k+2) (b+1) zero (Fin.snoc sum zero),zero⟩
def q1ScalarRWidth (w b k d : ℕ) : ℕ :=
  max (booleanSignedExprWidth w (q1ScalarRNumExpr k d)) (q1ScalarRDenWidth b k)+2
def q1ScalarRProgram (w b k d : ℕ) : BooleanDAGWord (w+1) (q1ScalarRWidth w b k d+1) :=
  booleanSignedProgramBinary (q1ScalarExprProgram w (q1ScalarRNumExpr k d)) (q1ScalarRDenProgram w b k)
    (q1ScalarMagnitudeDivProgram (max (booleanSignedExprWidth w (q1ScalarRNumExpr k d)) (q1ScalarRDenWidth b k)))

def q1DyadicScalarWordWidth (w b k d : ℕ) : ℕ :=
  max (max (q1ScalarTWidth w b d) (q1ScalarRWidth w b k d)) (q1ScalarSWidth w b d)
def q1ScalarPadWord {M a : ℕ} (v : ℕ) (hv : a ≤ v) (p : BooleanDAGWord M (a+1)) : BooleanDAGWord M (v+1) :=
  ⟨p.nodes,p.graph,booleanSignedWordPadTo a v hv p.zero p.output,p.zero⟩
def q1DyadicScalarT (w b k d : ℕ) : BooleanDAGWord (w+1) (q1DyadicScalarWordWidth w b k d+1) :=
  q1ScalarPadWord _ ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)) (q1ScalarTProgram w b d)
def q1DyadicScalarR (w b k d : ℕ) : BooleanDAGWord (w+1) (q1DyadicScalarWordWidth w b k d+1) :=
  q1ScalarPadWord _ ((Nat.le_max_right _ _).trans (Nat.le_max_left _ _)) (q1ScalarRProgram w b k d)
def q1DyadicScalarS (w b k d : ℕ) : BooleanDAGWord (w+1) (q1DyadicScalarWordWidth w b k d+1) :=
  q1ScalarPadWord _ (Nat.le_max_right _ _) (q1ScalarSProgram w b d)
def q1ScalarPack3 {M v : ℕ} (p q r : BooleanDAGWord M (v+1)) : BooleanDAGWord M (3*(v+1)) :=
  let t := booleanDAGAppendWord p.graph (fun j => ⟨j.val,by have := j.isLt; omega⟩) q
  let u := booleanDAGAppendWord t.graph (fun j => ⟨j.val,by have := j.isLt; omega⟩) r
  ⟨u.nodes,u.graph,
    (fun j => if hj : j.val < v+1 then
      Fin.castLE (by change M+p.nodes ≤ M+(p.nodes+q.nodes+r.nodes); omega) (p.output ⟨j.val,hj⟩)
    else if hk : j.val < 2*(v+1) then
      Fin.castLE (by change M+t.nodes ≤ M+(t.nodes+r.nodes); omega) (t.output ⟨j.val-(v+1),by omega⟩)
    else u.output ⟨j.val-2*(v+1),by have := j.isLt; omega⟩),
    Fin.castLE (by change M+p.nodes ≤ M+(p.nodes+q.nodes+r.nodes); omega) p.zero⟩
def q1DyadicScalarWordProgram (w b k d : ℕ) : BooleanDAGWord (w+1) (3*(q1DyadicScalarWordWidth w b k d+1)) :=
  q1ScalarPack3 (q1DyadicScalarT w b k d) (q1DyadicScalarR w b k d) (q1DyadicScalarS w b k d)
def q1DyadicScalarWordResult (w b k d : ℕ) (x : Reg (w+1)) : Reg (3*(q1DyadicScalarWordWidth w b k d+1)) :=
  let p := q1DyadicScalarWordProgram w b k d
  fun j => booleanDAGValue p.graph x (p.output j)
def q1DyadicScalarWord (w b k d : ℕ) (x : Reg (w+1)) (s : Fin 3) : Reg (q1DyadicScalarWordWidth w b k d+1) :=
  fun j => q1DyadicScalarWordResult w b k d x ⟨s.val*(q1DyadicScalarWordWidth w b k d+1)+j.val,by
    have := s.isLt; have := j.isLt; nlinarith⟩
def q1DyadicScalarWordValue (w b k d : ℕ) (x : Reg (w+1)) (s : Fin 3) : ℤ :=
  let U := q1DyadicScalarWordWidth w b k d
  let a := q1DyadicScalarWord w b k d x s
  booleanWordSignedValue U (fun j => a j.castSucc) (a (Fin.last U))
def q1DyadicScalarInputValue (w : ℕ) (x : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => x j.castSucc) (x (Fin.last w))

end QuantumAlgorithmResearch.RitzQuantumAccess

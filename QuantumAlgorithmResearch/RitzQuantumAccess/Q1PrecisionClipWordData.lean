import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedLowWordData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncodingData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivisionData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedAdditionData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGRootData
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicModel
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSpliceData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual signed floor division by eight and symmetric clipping.
The comparison and mux act on retained selectors. The final low-word selection
is justified by the clipping bound in the value proof. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
attribute [local irreducible] booleanWordSignedDivProgram booleanWordMuxDAG

def q1PrecisionClipDivWidth (w : ℕ) : ℕ := max w 4
def q1PrecisionClipWorkWidth (w q : ℕ) : ℕ := max (q1PrecisionClipDivWidth w+2) (q+1)
def q1PrecisionClipStart (w : ℕ) : BooleanDAGWord (w+1) 0 :=
  ⟨2,((.nil : BooleanDAG (w+1) 0).snoc (.constant false)).snoc (.constant true),Fin.elim0,⟨w+1,by omega⟩⟩
def q1PrecisionClipDivSource (w : ℕ) : Fin (2*q1PrecisionClipDivWidth w+1) → Fin (w+1+2) :=
  let V := q1PrecisionClipDivWidth w
  let zero : Fin (w+1+2) := ⟨w+1,by omega⟩
  let one : Fin (w+1+2) := ⟨w+2,by omega⟩
  let a := booleanSignedWordPadTo w V (by dsimp [V,q1PrecisionClipDivWidth]; omega) zero
    (fun k => (⟨k.val,by have := k.isLt; omega⟩ : Fin (w+1+2)))
  let D : Fin V → Fin (w+1+2) := fun k => if booleanWordEncode V 8 k then one else zero
  Fin.snoc (booleanRootPair V (fun k => a k.castSucc) D) (a (Fin.last V))
def q1PrecisionClipDivide (w : ℕ) : BooleanDAGWord (w+1) (q1PrecisionClipDivWidth w+3) :=
  let p := q1PrecisionClipStart w
  let h := booleanWordSignedDivProgram (q1PrecisionClipDivWidth w)
  let u := booleanDAGAppendWord p.graph (q1PrecisionClipDivSource w) h
  ⟨u.nodes,u.graph,u.output,Fin.castLE (by change w+1+2≤w+1+(2+h.nodes); omega) p.zero⟩
def q1PrecisionClipOne (w : ℕ) : Fin (w+1+(q1PrecisionClipDivide w).nodes) :=
  ⟨w+2,by change w+2<w+1+(2+(booleanWordSignedDivProgram (q1PrecisionClipDivWidth w)).nodes); omega⟩
def q1PrecisionClipPad (w q : ℕ) : Fin (q1PrecisionClipWorkWidth w q+1) → Fin (w+1+(q1PrecisionClipDivide w).nodes) :=
  let V := q1PrecisionClipDivWidth w
  let A := q1PrecisionClipWorkWidth w q
  let p := q1PrecisionClipDivide w
  booleanSignedWordPadTo (V+2) A (Nat.le_max_left _ _) p.zero p.output
def q1PrecisionClipCap (w q : ℕ) : Fin (q1PrecisionClipWorkWidth w q) → Fin (w+1+(q1PrecisionClipDivide w).nodes) :=
  fun k => if booleanWordEncode (q1PrecisionClipWorkWidth w q) (2^q) k then q1PrecisionClipOne w else (q1PrecisionClipDivide w).zero

def q1PrecisionClipCompareKernel (A : ℕ) : BooleanDAGWord (2*A) (A+1) :=
  ⟨7*A+1+3*A+1,booleanWordCondSubDAG A,booleanWordCondSubSelect A,⟨2*A,by omega⟩⟩
def q1PrecisionClipCompareSource (w q : ℕ) : Fin (2*q1PrecisionClipWorkWidth w q) → Fin (w+1+(q1PrecisionClipDivide w).nodes) :=
  booleanRootPair (q1PrecisionClipWorkWidth w q) (q1PrecisionClipCap w q) (fun k => q1PrecisionClipPad w q k.castSucc)
def q1PrecisionClipCompare (w q : ℕ) : BooleanDAGWord (w+1) (q1PrecisionClipWorkWidth w q+1) :=
  let p := q1PrecisionClipDivide w
  let h := q1PrecisionClipCompareKernel (q1PrecisionClipWorkWidth w q)
  let u := booleanDAGAppendWord p.graph (q1PrecisionClipCompareSource w q) h
  ⟨u.nodes,u.graph,u.output,Fin.castLE (by change w+1+p.nodes≤w+1+(p.nodes+h.nodes); omega) p.zero⟩
def q1PrecisionClipLift (w q : ℕ) : Fin (w+1+(q1PrecisionClipDivide w).nodes) → Fin (w+1+(q1PrecisionClipCompare w q).nodes) :=
  Fin.castLE (by change w+1+(q1PrecisionClipDivide w).nodes≤
    w+1+((q1PrecisionClipDivide w).nodes+(q1PrecisionClipCompareKernel (q1PrecisionClipWorkWidth w q)).nodes); omega)
def q1PrecisionClipMuxSource (w q : ℕ) : Fin (2*q1PrecisionClipWorkWidth w q+1) → Fin (w+1+(q1PrecisionClipCompare w q).nodes) :=
  let A := q1PrecisionClipWorkWidth w q
  let lift := q1PrecisionClipLift w q
  Fin.snoc (booleanRootPair A (fun k => lift (q1PrecisionClipPad w q k.castSucc))
    (fun k => lift (q1PrecisionClipCap w q k))) ((q1PrecisionClipCompare w q).output (Fin.last A))

def q1PrecisionClipWordProgram (w q : ℕ) : BooleanDAGWord (w+1) (q+2) :=
  let A := q1PrecisionClipWorkWidth w q
  let p := q1PrecisionClipCompare w q
  let r := q1PrecisionClipMuxSource w q
  let nodes := p.nodes+3*A
  let lift : Fin (w+1+p.nodes) → Fin (w+1+nodes) := Fin.castLE (by dsimp [nodes]; omega)
  let word : Fin (A+1) → Fin (w+1+nodes) :=
    Fin.snoc (fun k => booleanSpliceSource r (booleanWordMuxSelect A k))
      (lift (q1PrecisionClipLift w q (q1PrecisionClipPad w q (Fin.last A))))
  ⟨nodes,booleanDAGSplice p.graph r (booleanWordMuxDAG A),
    booleanSignedWordLow A (q+1) (Nat.le_max_right _ _) word,lift p.zero⟩
def q1PrecisionClipWordResult (w q : ℕ) (x : Reg (w+1)) : Reg (q+2) :=
  let P := q1PrecisionClipWordProgram w q
  fun k => booleanDAGValue P.graph x (P.output k)
def q1PrecisionClipWordValue (w q : ℕ) (x : Reg (w+1)) : ℤ :=
  booleanWordSignedValue (q+1) (fun k => q1PrecisionClipWordResult w q x k.castSucc)
    (q1PrecisionClipWordResult w q x (Fin.last (q+1)))
def q1PrecisionClipInputValue (w : ℕ) (x : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun k => x k.castSucc) (x (Fin.last w))
def q1PrecisionClipNodeBound (w q : ℕ) : ℕ := 32*(w+q+8)^2

end QuantumAlgorithmResearch.RitzQuantumAccess

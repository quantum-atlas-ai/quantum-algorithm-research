import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BoundedAngleWordData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FixedExpWordData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PrecisionClipWordData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The original frequency word produces its actual Q1 cosine numerator.
Angle, integer exponential, precision conversion and clipping share one graph.
A real zero-frequency test selects the exact constant label. Classical pi,
static-scale and circuit-description construction costs remain separate. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
attribute [local irreducible] q1BoundedAngleWordProgram q1FixedExpWordProgram
  q1PrecisionClipWordProgram booleanWordMuxDAG

def q1CosWordAngleWidth (N n q : ℕ) : ℕ := q1BoundedAngleWordWidth N n q
def q1CosWordExpWidth (N n q : ℕ) : ℕ :=
  q1FixedExpWordWidth (q1CosWordAngleWidth N n q) (q+3) (q+3)
def q1CosWordExpSource (N n q : ℕ) : Fin (2*(q1CosWordAngleWidth N n q+1)) →
    Fin (n+(q1BoundedAngleWordProgram N n q).nodes) :=
  let p := q1BoundedAngleWordProgram N n q
  booleanRootPair (q1CosWordAngleWidth N n q+1) (fun _ => p.zero) p.output
def q1CosWordExp (N n q : ℕ) : BooleanDAGWord n (q1CosWordExpWidth N n q+1) :=
  let p := q1BoundedAngleWordProgram N n q
  let h := q1FixedExpWordProgram (q1CosWordAngleWidth N n q) (q+3) (q+3)
  let u := booleanDAGAppendWord p.graph (q1CosWordExpSource N n q) h
  ⟨u.nodes,u.graph,u.output,Fin.castLE (by change n+p.nodes ≤ n+(p.nodes+h.nodes); omega) p.zero⟩
def q1CosWordFinish (N n q : ℕ) : BooleanDAGWord n (q+2) :=
  let p := q1CosWordExp N n q
  let h := q1PrecisionClipWordProgram (q1CosWordExpWidth N n q) q
  let u := booleanDAGAppendWord p.graph p.output h
  ⟨u.nodes,u.graph,u.output,Fin.castLE (by change n+p.nodes ≤ n+(p.nodes+h.nodes); omega) p.zero⟩

def q1CosWordNonzeroKernel (n : ℕ) : BooleanDAGWord (2*n) 1 :=
  ⟨3*n+1,booleanWordNonzeroPrefix n n (le_refl n),(fun _ => ⟨2*n+3*n,by omega⟩),⟨2*n,by omega⟩⟩
def q1CosWordNonzeroSource (N n q : ℕ) : Fin (2*n) → Fin (n+(q1CosWordFinish N n q).nodes) :=
  booleanRootPair n (fun _ => (q1CosWordFinish N n q).zero)
    (fun k => ⟨k.val,by have := k.isLt; omega⟩)
def q1CosWordNonzero (N n q : ℕ) : BooleanDAGWord n 1 :=
  let p := q1CosWordFinish N n q
  let h := q1CosWordNonzeroKernel n
  let u := booleanDAGAppendWord p.graph (q1CosWordNonzeroSource N n q) h
  ⟨u.nodes,u.graph,u.output,Fin.castLE (by change n+p.nodes ≤ n+(p.nodes+h.nodes); omega) p.zero⟩
attribute [local irreducible] q1CosWordExp q1CosWordFinish q1CosWordNonzero

def q1CosWordControl (N n q : ℕ) : BooleanDAGWord n 2 :=
  let p := q1CosWordNonzero N n q
  let g := (p.graph.snoc (.neg (p.output 0))).snoc (.constant true)
  ⟨p.nodes+2,g,(fun k => if k.val=0 then ⟨n+p.nodes,by omega⟩ else ⟨n+p.nodes+1,by omega⟩),
    Fin.castLE (by omega) p.zero⟩
attribute [local irreducible] q1CosWordControl
def q1CosWordOldFinish (N n q : ℕ) : Fin (q+2) → Fin (n+(q1CosWordControl N n q).nodes) :=
  fun k => Fin.castLE (by unfold q1CosWordControl q1CosWordNonzero; change n+(q1CosWordFinish N n q).nodes ≤
    n+((q1CosWordFinish N n q).nodes+(3*n+1)+2); omega) ((q1CosWordFinish N n q).output k)
def q1CosWordLiteral (N n q : ℕ) : Fin (q+2) → Fin (n+(q1CosWordControl N n q).nodes) :=
  let p := q1CosWordControl N n q
  Fin.snoc (fun k => if booleanWordEncode (q+1) (2^q) k then p.output 1 else p.zero) p.zero
def q1CosWordMuxSource (N n q : ℕ) : Fin (2*(q+2)+1) → Fin (n+(q1CosWordControl N n q).nodes) :=
  Fin.snoc (booleanRootPair (q+2) (q1CosWordLiteral N n q) (q1CosWordOldFinish N n q))
    ((q1CosWordControl N n q).output 0)
def q1CosWordProgram (N n q : ℕ) : BooleanDAGWord n (q+2) :=
  let p := q1CosWordControl N n q
  let r := q1CosWordMuxSource N n q
  let O := q+2
  ⟨p.nodes+3*O,booleanDAGSplice p.graph r (booleanWordMuxDAG O),
    (fun k => booleanSpliceSource r (booleanWordMuxSelect O k)),Fin.castLE (by omega) p.zero⟩
attribute [local irreducible] q1CosWordProgram
def q1CosWordResult (N n q : ℕ) (x : Reg n) : Reg (q+2) :=
  let P := q1CosWordProgram N n q
  fun k => booleanDAGValue P.graph x (P.output k)
def q1CosWordValue (N n q : ℕ) (x : Reg n) : ℤ :=
  booleanWordSignedValue (q+1) (fun k => q1CosWordResult N n q x k.castSucc)
    (q1CosWordResult N n q x (Fin.last (q+1)))
def q1CosWordExpected (N n q : ℕ) (x : Reg n) : ℤ :=
  if booleanWordLSBValue n x=0 then (2:ℤ)^q else
    gaussianClampScalar q (gaussianShiftScalar (q+3) q
      (gaussianIntegerDyadicExp (q+3)
        (0,(8:ℤ)*(q1AngleScan (gaussianIntegerPi q) N (booleanWordLSBValue n x) q).quotient) 8 (q+3)).1)

def q1CosWordHeightBound (N n q : ℕ) : ℕ := q1BoundedAngleWidthBound N n q
def q1CosWordTaylorBound (N n q : ℕ) : ℕ :=
  (q+78)*(2*q1CosWordHeightBound N n q+q+11+(q+78).size)+1
def q1CosWordExpBound (N n q : ℕ) : ℕ := 32*q1CosWordTaylorBound N n q+q+36
def q1CosWordExpNodeBound (N n q : ℕ) : ℕ :=
  let T := q1CosWordTaylorBound N n q
  let E := q1CosWordExpBound N n q
  2+(q+77)*(2048*(2*T+5)^2+3)+146112*(E+1)^2
def q1CosWordNodeBound (N n q : ℕ) : ℕ :=
  q1BoundedAngleNodeBound N n q+q1CosWordExpNodeBound N n q+
    32*(q1CosWordExpBound N n q+q+8)^2+3*n+3*q+9

end QuantumAlgorithmResearch.RitzQuantumAccess

import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerAngleData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpressionData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncodingData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivisionData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDotData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedMultiplicationData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Actual Machin-angle quotient from a raw frequency word

The finite pi fraction is computed from the static precision parameter. Its bits
are written using two real constant nodes, then signed multiplication and division
are executed. Classical pi preprocessing and description generation retain their
separate cost obligations; no raw pi oracle or supplied fraction is an input.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
attribute [local irreducible] booleanWordSignedMulProgram booleanWordSignedDivProgram

def q1AngleWordMagnitudeWidth (N n p : ℕ) : ℕ :=
  max (max (gaussianIntegerPi p).numerator.natAbs.size ((gaussianIntegerPi p).denominator*N).size) n+1
def q1AngleWordDivWidth (N n a p : ℕ) : ℕ := 2*q1AngleWordMagnitudeWidth N n p+a

def q1AngleWordBase (n : ℕ) : BooleanDAG n 2 :=
  ((.nil : BooleanDAG n 0).snoc (.constant false)).snoc (.constant true)
def q1AngleWordZero (n : ℕ) : Fin (n+2) := ⟨n,by omega⟩
def q1AngleWordOne (n : ℕ) : Fin (n+2) := ⟨n+1,by omega⟩
def q1AngleWordLiteral (n w : ℕ) (z : ℤ) : Fin (w+1) → Fin (n+2) :=
  fun j => if (Fin.snoc (booleanWordEncode w z.natAbs) (decide (z<0)) : Reg (w+1)) j
    then q1AngleWordOne n else q1AngleWordZero n

def q1AngleWordFrequency (N n p : ℕ) : Fin (q1AngleWordMagnitudeWidth N n p+1) → Fin (n+2) :=
  let W := q1AngleWordMagnitudeWidth N n p
  booleanSignedWordPadTo n W (by dsimp only [W,q1AngleWordMagnitudeWidth]; omega) (q1AngleWordZero n)
    (Fin.snoc (fun j : Fin n => (⟨j.val,by have := j.isLt; omega⟩ : Fin (n+2))) (q1AngleWordZero n))
def q1AngleWordMul (N n p : ℕ) : BooleanDAGWord n (2*q1AngleWordMagnitudeWidth N n p+1) :=
  let W := q1AngleWordMagnitudeWidth N n p
  booleanDAGAppendWord (q1AngleWordBase n)
    (booleanSignedPairSelect W (q1AngleWordLiteral n W (gaussianIntegerPi p).numerator) (q1AngleWordFrequency N n p))
    (booleanWordSignedMulProgram W)
def q1AngleWordOld (N n p : ℕ) : Fin (n+2) → Fin (n+(q1AngleWordMul N n p).nodes) :=
  Fin.castLE (by change n+2 ≤ n+(2+(booleanWordSignedMulProgram (q1AngleWordMagnitudeWidth N n p)).nodes); omega)
def q1AngleWordNumerator (N n a p : ℕ) :
    Fin (q1AngleWordDivWidth N n a p+1) → Fin (n+(q1AngleWordMul N n p).nodes) :=
  booleanSignedWordShift (2*q1AngleWordMagnitudeWidth N n p) a
    (q1AngleWordOld N n p (q1AngleWordZero n)) (q1AngleWordMul N n p).output
def q1AngleWordDenominator (N n a p : ℕ) :
    Fin (q1AngleWordDivWidth N n a p+1) → Fin (n+(q1AngleWordMul N n p).nodes) :=
  fun j => q1AngleWordOld N n p (q1AngleWordLiteral n (q1AngleWordDivWidth N n a p)
    (((gaussianIntegerPi p).denominator*N : ℕ) : ℤ) j)
def q1AngleWordSource (N n a p : ℕ) :
    Fin (2*q1AngleWordDivWidth N n a p+1) → Fin (n+(q1AngleWordMul N n p).nodes) :=
  fun j => booleanSignedPairSelect (q1AngleWordDivWidth N n a p)
    (q1AngleWordNumerator N n a p) (q1AngleWordDenominator N n a p) ⟨j.val,by have := j.isLt; omega⟩
def q1AngleWordProgram (N n a p : ℕ) : BooleanDAGWord n (q1AngleWordDivWidth N n a p+3) :=
  let t := q1AngleWordMul N n p
  let u := booleanDAGAppendWord t.graph (q1AngleWordSource N n a p)
    (booleanWordSignedDivProgram (q1AngleWordDivWidth N n a p))
  ⟨u.nodes,u.graph,u.output,
    Fin.castLE (by change n+t.nodes ≤ n+(t.nodes+(booleanWordSignedDivProgram (q1AngleWordDivWidth N n a p)).nodes); omega)
      (q1AngleWordOld N n p (q1AngleWordZero n))⟩
def q1AngleWordResult (N n a p : ℕ) (x : Reg n) : Reg (q1AngleWordDivWidth N n a p+3) :=
  let P := q1AngleWordProgram N n a p
  fun j => booleanDAGValue P.graph x (P.output j)
def q1AngleWordValue (N n a p : ℕ) (x : Reg n) : ℤ :=
  let R := q1AngleWordDivWidth N n a p
  booleanWordSignedValue (R+2) (fun j => q1AngleWordResult N n a p x j.castSucc)
    (q1AngleWordResult N n a p x (Fin.last (R+2)))
def q1AngleWordNodeBound (N n a p : ℕ) : ℕ :=
  128*(16*(p+8)^2+N.size+n+a+2)^2

end QuantumAlgorithmResearch.RitzQuantumAccess

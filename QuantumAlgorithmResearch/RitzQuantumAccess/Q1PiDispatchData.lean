import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AngleWordData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1DyadicScalarWordData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedAdditionData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual bitlength-controlled selection of the original finite Machin fraction.
Only w+1 static precision cases are compiled. Classical construction of these
finite fractions and the circuit description retains a separate cost obligation. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false
attribute [local irreducible] q1AngleWordProgram q1AngleWordMul booleanWordMuxDAG

def q1PiDispatchWidth (w b : ℕ) : ℕ :=
  (Finset.range (w+1)).sup (fun i => max (gaussianIntegerPi (b+i+2)).numerator.natAbs.size
    (gaussianIntegerPi (b+i+2)).denominator.size)+1

def q1PiDispatchEncode (U k : ℕ) : Reg (2*(U+1)) :=
  booleanWordAdderInput (U+1)
    (Fin.snoc (booleanWordEncode U (gaussianIntegerPi k).numerator.natAbs) (decide ((gaussianIntegerPi k).numerator<0)))
    (Fin.snoc (booleanWordEncode U (gaussianIntegerPi k).denominator) false)
def q1PiDispatchDecode (U : ℕ) (x : Reg (2*(U+1))) (s : Fin 2) : ℤ :=
  let a : Reg (U+1) := fun j => x ⟨s.val*(U+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩
  booleanWordSignedValue U (fun j => a j.castSucc) (a (Fin.last U))

structure Q1PiDispatchState (w b : ℕ) where
  word : BooleanDAGWord (w+1) (2*(q1PiDispatchWidth w b+1))
  one : Fin (w+1+word.nodes)

def q1PiDispatchStart (w b : ℕ) : Q1PiDispatchState w b :=
  let z := q1AngleWordZero (w+1)
  let t := q1AngleWordOne (w+1)
  let P : BooleanDAGWord (w+1) (2*(q1PiDispatchWidth w b+1)) :=
    ⟨2,q1AngleWordBase (w+1),(fun j => if q1PiDispatchEncode (q1PiDispatchWidth w b) (b+2) j then t else z),z⟩
  ⟨P,t⟩
def q1PiDispatchStepSource (w b i : ℕ) (hi : i<w) (S : Q1PiDispatchState w b) :
    Fin (2*(2*(q1PiDispatchWidth w b+1))+1) → Fin (w+1+S.word.nodes) :=
  let O := 2*(q1PiDispatchWidth w b+1)
  fun j => if hj : j.val < O then
    if q1PiDispatchEncode (q1PiDispatchWidth w b) (b+i+3) ⟨j.val,hj⟩ then S.one else S.word.zero
  else if hk : j.val < 2*O then S.word.output ⟨j.val-O,by omega⟩
  else ⟨i,by omega⟩
def q1PiDispatchStep (w b i : ℕ) (hi : i<w) (S : Q1PiDispatchState w b) : Q1PiDispatchState w b :=
  let O := 2*(q1PiDispatchWidth w b+1)
  let r := q1PiDispatchStepSource w b i hi S
  let P : BooleanDAGWord (w+1) O :=
    ⟨S.word.nodes+3*O,booleanDAGSplice S.word.graph r (booleanWordMuxDAG O),
      (fun j => booleanSpliceSource r (booleanWordMuxSelect O j)),
      Fin.castLE (by omega) S.word.zero⟩
  ⟨P,Fin.castLE (by change w+1+S.word.nodes ≤ w+1+(S.word.nodes+3*O); omega) S.one⟩
def q1PiDispatchPrefix (w b : ℕ) : (i : ℕ) → i≤w → Q1PiDispatchState w b
  | 0, _ => q1PiDispatchStart w b
  | i+1, hi => q1PiDispatchStep w b i (by omega) (q1PiDispatchPrefix w b i (by omega))
def q1PiDispatchProgram (w b : ℕ) : BooleanDAGWord (w+1) (2*(q1PiDispatchWidth w b+1)) :=
  (q1PiDispatchPrefix w b w (Nat.le_refl w)).word
def q1PiDispatchResult (w b : ℕ) (x : Reg (w+1)) : Reg (2*(q1PiDispatchWidth w b+1)) :=
  let P := q1PiDispatchProgram w b
  fun j => booleanDAGValue P.graph x (P.output j)
def q1PiDispatchNodeBound (w b : ℕ) : ℕ :=
  2+6*w*(16*(b+w+10)^2+2)

attribute [local irreducible] q1PiDispatchProgram q1PiDispatchPrefix q1PiDispatchStep

def q1AnglePiProgram (N n a p b : ℕ) : BooleanDAGWord n (2*(q1PiDispatchWidth (q1AngleWordDivWidth N n a p+2) b+1)) :=
  booleanDAGAppendWord (q1AngleWordProgram N n a p).graph (q1AngleWordProgram N n a p).output
    (q1PiDispatchProgram (q1AngleWordDivWidth N n a p+2) b)
def q1AnglePiResult (N n a p b : ℕ) (x : Reg n) : Reg (2*(q1PiDispatchWidth (q1AngleWordDivWidth N n a p+2) b+1)) :=
  let P := q1AnglePiProgram N n a p b
  fun j => booleanDAGValue P.graph x (P.output j)
def q1AnglePiAngle (N n a p b : ℕ) : Fin (q1AngleWordDivWidth N n a p+3) → Fin (n+(q1AnglePiProgram N n a p b).nodes) :=
  fun j => Fin.castLE (by
    change n+(q1AngleWordProgram N n a p).nodes ≤
      n+((q1AngleWordProgram N n a p).nodes+(q1PiDispatchProgram (q1AngleWordDivWidth N n a p+2) b).nodes)
    omega) ((q1AngleWordProgram N n a p).output j)
def q1AnglePiHeightBound (N n a p : ℕ) : ℕ := 2*(16*(p+8)^2+N.size+n+1)+a+2
def q1AnglePiNodeBound (N n a p b : ℕ) : ℕ :=
  q1AngleWordNodeBound N n a p+q1PiDispatchNodeBound (q1AnglePiHeightBound N n a p) b

end QuantumAlgorithmResearch.RitzQuantumAccess

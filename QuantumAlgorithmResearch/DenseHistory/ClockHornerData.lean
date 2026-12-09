import QuantumAlgorithmResearch.DenseHistory.ClockIntegerPolynomial
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpressionData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedLowWordData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncodingData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! An actual shared Boolean graph for clock-polynomial Horner evaluation.
Only the clock index is an input. Coefficients are static program constants;
intermediate integer words are retained at a generated width. All Boolean node
workspace remains in the physical ledger of the existing compiler. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

def clockIndexExpr (n : ℕ) : BooleanSignedExpr 1 :=
  .add (.shift (.input 0) 2) (.add (.pow2 1) (.neg (.pow2 (n+1))))
def clockSquareExpr (n : ℕ) : BooleanSignedExpr 1 := .mul (clockIndexExpr n) (clockIndexExpr n)
def clockSquareWidth (n : ℕ) : ℕ := booleanSignedExprWidth n (clockSquareExpr n)

def clockHornerExpr : BooleanSignedExpr 3 := .add (.input 2) (.mul (.input 0) (.input 1))
def clockHornerKernelWidth (W : ℕ) : ℕ := booleanSignedExprWidth W clockHornerExpr
def clockHornerKernel (W : ℕ) := booleanSignedExprProgram W clockHornerExpr

theorem clockHornerKernelWidth_eq (W : ℕ) : clockHornerKernelWidth W = 2*W+1 := by
  simp only [clockHornerKernelWidth,clockHornerExpr,booleanSignedExprWidth,Nat.max_self]
  omega

def integerHornerBound (cs : List ℤ) (A : ℕ) : ℕ :=
  ((cs.map Int.natAbs).sum+1)*(A+1)^cs.length
def clockHornerWidth (n : ℕ) (cs : List ℤ) : ℕ :=
  clockSquareWidth n+(integerHornerBound cs (4*(2^n)^2)).size+1

structure ClockHornerState (n W : ℕ) where
  nodes : ℕ
  graph : BooleanDAG n nodes
  square : Fin (W+1) → Fin (n+nodes)
  value : Fin (W+1) → Fin (n+nodes)
  zero : Fin (n+nodes)
  one : Fin (n+nodes)

def clockHornerConstants (n : ℕ) : BooleanDAG n 2 :=
  ((.nil : BooleanDAG n 0).snoc (.constant false)).snoc (.constant true)

def clockSquareSource (n : ℕ) : Fin (1*(n+1)) → Fin (n+2) := fun k =>
  if hk : k.val < n then ⟨k.val,by omega⟩ else ⟨n,by omega⟩

def clockSquareProgram (n : ℕ) : BooleanDAGWord n (clockSquareWidth n+1) :=
  booleanDAGAppendWord (clockHornerConstants n) (clockSquareSource n)
    (booleanSignedExprProgram n (clockSquareExpr n))

def clockHornerSeed (n W : ℕ) (hW : clockSquareWidth n ≤ W) : ClockHornerState n W :=
  let p := clockSquareProgram n
  let zero : Fin (n+p.nodes) := ⟨n,by dsimp [p,clockSquareProgram,booleanDAGAppendWord]; omega⟩
  let one : Fin (n+p.nodes) := ⟨n+1,by dsimp [p,clockSquareProgram,booleanDAGAppendWord]; omega⟩
  ⟨p.nodes,p.graph,booleanSignedWordPadTo (clockSquareWidth n) W hW zero p.output,
    (fun _ => zero),zero,one⟩

/-- Static coefficient bits select the already-created zero/one nodes. -/
def clockHornerLiteral {n W : ℕ} (p : ClockHornerState n W) (c : ℤ) :
    Fin (W+1) → Fin (n+p.nodes) :=
  Fin.snoc (fun k => if booleanWordEncode W c.natAbs k then p.one else p.zero)
    (if c < 0 then p.one else p.zero)

def clockHornerSource {n W : ℕ} (p : ClockHornerState n W) (c : ℤ) :
    Fin (3*(W+1)) → Fin (n+p.nodes) := fun k =>
  let j : Fin (W+1) := ⟨k.val%(W+1),Nat.mod_lt _ (by omega)⟩
  if k.val/(W+1)=0 then p.square j
  else if k.val/(W+1)=1 then p.value j else clockHornerLiteral p c j

def clockHornerStep {n W : ℕ} (p : ClockHornerState n W) (c : ℤ) : ClockHornerState n W :=
  let q := booleanDAGAppendWord p.graph (clockHornerSource p c) (clockHornerKernel W)
  let lift : Fin (n+p.nodes) → Fin (n+q.nodes) :=
    Fin.castLE (by dsimp only [q,booleanDAGAppendWord]; omega)
  ⟨q.nodes,q.graph,(fun k => lift (p.square k)),
    booleanSignedWordLow (clockHornerKernelWidth W) W (by rw [clockHornerKernelWidth_eq]; omega) q.output,
    lift p.zero,lift p.one⟩

def clockHornerPrefix (n W : ℕ) (hW : clockSquareWidth n ≤ W) : List ℤ → ClockHornerState n W
  | [] => clockHornerSeed n W hW
  | c::cs => clockHornerStep (clockHornerPrefix n W hW cs) c

def clockHornerProgram (n : ℕ) (cs : List ℤ) : BooleanDAGWord n (clockHornerWidth n cs+1) :=
  let W := clockHornerWidth n cs
  let p := clockHornerPrefix n W (by dsimp only [W,clockHornerWidth]; omega) cs
  ⟨p.nodes,p.graph,p.value,p.zero⟩

def clockHornerResult (n : ℕ) (cs : List ℤ) (x : Reg n) : Reg (clockHornerWidth n cs+1) :=
  let p := clockHornerProgram n cs
  fun j => booleanDAGValue p.graph x (p.output j)
def clockHornerValue (n : ℕ) (cs : List ℤ) (x : Reg n) : ℤ :=
  let W := clockHornerWidth n cs
  booleanWordSignedValue W (fun k => clockHornerResult n cs x k.castSucc)
    (clockHornerResult n cs x (Fin.last W))

def clockHornerNodeBound (n : ℕ) (cs : List ℤ) : ℕ :=
  2+booleanSignedExprBudget n (clockSquareExpr n)+
    cs.length*booleanSignedExprBudget (clockHornerWidth n cs) clockHornerExpr

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

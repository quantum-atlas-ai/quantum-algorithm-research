import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectEntryData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Execution objects for the original new-node real block.
One actual two-cosine/coarsezero prefix feeds a new signed expression for the
original new-node real block. Column phase and outer mesh factor are separate. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram q1FrequencyRitzPrefix0 q1FrequencyRitzPrefix
  q1NodalDirectEntryPrefix

abbrev Q1NodalNewNodeExpr := BooleanSignedExpr 7

def q1NodalNewNodeEntryPrecision (N p : ℕ) : ℕ := p+4*N.size+16
def q1NodalNewNodeEntryScaleBits (p : ℕ) : ℕ := p+8
def q1NodalNewNodeEntryThresholdBits (p : ℕ) : ℕ := p+14

def q1NodalNewNodeExprSub (a b : Q1NodalNewNodeExpr) : Q1NodalNewNodeExpr := .add a (.neg b)
def q1NodalNewNodeExprOneMinus (a : Q1NodalNewNodeExpr) : Q1NodalNewNodeExpr :=
  q1NodalNewNodeExprSub (.pow2 0) a
def q1NodalNewNodeExprThree : Q1NodalNewNodeExpr := .add (.pow2 0) (.pow2 1)

def q1NodalNewNodeExprA (q : ℕ) (i : Fin 7) : Q1NodalNewNodeExpr :=
  q1NodalNewNodeExprSub (.pow2 (2*q)) (.mul (.input i) (.input i))
def q1NodalNewNodeExprG (q : ℕ) : Q1NodalNewNodeExpr :=
  q1NodalNewNodeExprSub
    (.mul q1NodalNewNodeExprThree
      (.shift (.add (q1NodalNewNodeExprA q 0) (q1NodalNewNodeExprA q 1)) (2*q)))
    (.shift (.mul (q1NodalNewNodeExprA q 0) (q1NodalNewNodeExprA q 1)) 2)
def q1NodalNewNodeExprCosSign (i : Fin 7) : Q1NodalNewNodeExpr :=
  q1NodalNewNodeExprOneMinus (.shift (.input i) 1)
def q1NodalNewNodeExprV (q : ℕ) : Q1NodalNewNodeExpr :=
  .mul (.add (.pow2 q) (.mul (q1NodalNewNodeExprCosSign 2) (.input 0)))
    (.add (.pow2 q) (.mul (q1NodalNewNodeExprCosSign 3) (.input 1)))

/-- The fourth padded column f=00 is zero; other f denote 01/10/11. -/
def q1NodalNewNodeExprActive : Q1NodalNewNodeExpr :=
  q1NodalNewNodeExprSub (.add (.input 4) (.input 5)) (.mul (.input 4) (.input 5))
def q1NodalNewNodeExprParitySign : Q1NodalNewNodeExpr :=
  .mul (q1NodalNewNodeExprOneMinus (.shift (.mul (.input 2) (.input 4)) 1))
    (q1NodalNewNodeExprOneMinus (.shift (.mul (.input 3) (.input 5)) 1))
def q1NodalNewNodeExprT (q : ℕ) : Q1NodalNewNodeExpr :=
  .add
    (.mul (.mul (.input 1) (q1NodalNewNodeExprA q 0))
      (.mul (q1NodalNewNodeExprOneMinus (.input 4)) (.input 5)))
    (.mul (.mul (.input 0) (q1NodalNewNodeExprA q 1))
      (.mul (.input 4) (q1NodalNewNodeExprOneMinus (.input 5))))
def q1NodalNewNodeExprNonconstantRow : Q1NodalNewNodeExpr :=
  q1NodalNewNodeExprOneMinus
    (.mul (q1NodalNewNodeExprOneMinus (.input 2)) (q1NodalNewNodeExprOneMinus (.input 3)))

def q1NodalNewNodeExprP (q : ℕ) : Q1NodalNewNodeExpr :=
  q1NodalNewNodeExprSub
    (.mul (.shift (q1NodalNewNodeExprG q) (q+1))
      (.mul q1NodalNewNodeExprActive q1NodalNewNodeExprParitySign))
    (.mul q1NodalNewNodeExprThree
      (.mul (q1NodalNewNodeExprV q) (q1NodalNewNodeExprT q)))
def q1NodalNewNodeExprZeroP : Q1NodalNewNodeExpr :=
  .mul (.mul q1NodalNewNodeExprActive q1NodalNewNodeExprParitySign)
    q1NodalNewNodeExprNonconstantRow
def q1NodalNewNodeExprSelect (a b : Q1NodalNewNodeExpr) : Q1NodalNewNodeExpr :=
  .add (.mul (q1NodalNewNodeExprOneMinus (.input 6)) a) (.mul (.input 6) b)
def q1NodalNewNodeExprNumerator (q : ℕ) : Q1NodalNewNodeExpr :=
  q1NodalNewNodeExprSelect (q1NodalNewNodeExprP q) q1NodalNewNodeExprZeroP
def q1NodalNewNodeExprDenominator (q : ℕ) : Q1NodalNewNodeExpr :=
  q1NodalNewNodeExprSelect (.shift (q1NodalNewNodeExprG q) (q+2)) (.pow2 1)
def q1NodalNewNodeEntryQuotientExpr (q s : ℕ) : Q1NodalNewNodeExpr :=
  .ratio (.shift (q1NodalNewNodeExprNumerator q) s) (q1NodalNewNodeExprDenominator q)
def q1NodalNewNodeEntryExpr (q s : ℕ) : Q1NodalNewNodeExpr :=
  .add (q1NodalNewNodeEntryQuotientExpr q s) (.pow2 (s+5))

/-- Exactly the old actual retained two-cosine/coarsezero producer. -/
abbrev q1NodalNewNodeEntryPrefix (N n q : ℕ) :
    BooleanDAGWord (q1FrequencyRitzInputWidth n) 1 := q1NodalDirectEntryPrefix N n q
/-- Exactly the old seven actual signed source selectors, in C1/C2/e1/e2/f1/f2/z order. -/
abbrev q1NodalNewNodeEntryExprSource (N n q : ℕ) :
    Fin (7*((q+1)+1)) →
      Fin (q1FrequencyRitzInputWidth n+(q1NodalNewNodeEntryPrefix N n q).nodes) :=
  q1NodalDirectEntryExprSource N n q

def q1NodalNewNodeEntryFullProgram (N p : ℕ) :
    BooleanDAGWord (q1FrequencyRitzInputWidth N.size)
      (booleanSignedExprWidth (q1NodalNewNodeEntryPrecision N p+1)
        (q1NodalNewNodeEntryExpr (q1NodalNewNodeEntryPrecision N p)
          (q1NodalNewNodeEntryScaleBits p))+1) :=
  let q := q1NodalNewNodeEntryPrecision N p
  let s := q1NodalNewNodeEntryScaleBits p
  booleanDAGAppendWord (q1NodalNewNodeEntryPrefix N N.size q).graph
    (q1NodalNewNodeEntryExprSource N N.size q)
    (booleanSignedExprProgram (q+1) (q1NodalNewNodeEntryExpr q s))

attribute [local irreducible] q1NodalNewNodeEntryFullProgram

/-- Actual low magnitude selectors reversed to the existing comparator MSB convention. -/
def q1NodalNewNodeEntryProgram (N p : ℕ) :
    BooleanDAGWord (q1FrequencyRitzInputWidth N.size) (q1NodalNewNodeEntryThresholdBits p) :=
  let u := q1NodalNewNodeEntryFullProgram N p
  ⟨u.nodes,u.graph,(fun j => u.output (Fin.castSucc ⟨(Fin.rev j).val,by
    apply Nat.lt_of_lt_of_le (Fin.rev j).isLt
    change p+14 ≤ max
      (booleanSignedExprWidth (q1NodalNewNodeEntryPrecision N p+1)
        (q1NodalNewNodeEntryQuotientExpr (q1NodalNewNodeEntryPrecision N p) (p+8)))
      (p+14)+1
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)⟩)),u.zero⟩

attribute [local irreducible] q1NodalNewNodeEntryProgram

def q1NodalNewNodeEntryResult (N p : ℕ)
    (x : Reg (q1FrequencyRitzInputWidth N.size)) : Reg (q1NodalNewNodeEntryThresholdBits p) :=
  let P := q1NodalNewNodeEntryProgram N p
  fun j => booleanDAGValue P.graph x (P.output j)

/-- Mathematical integer label of the actual valid input, not an input oracle. -/
def q1NodalNewNodeEntryInteger (N : ℕ) [NeZero N] (p : ℕ)
    (j l : Fin N) (e f : Fin 2 × Fin 2) : ℤ :=
  let q := q1NodalNewNodeEntryPrecision N p
  let s := q1NodalNewNodeEntryScaleBits p
  let input : Fin 7 → ℤ :=
    ![q1AngleCosineNumerator N j q q q,q1AngleCosineNumerator N l q q q,
      if e.1=1 then 1 else 0,if e.2=1 then 1 else 0,
      if f.1=1 then 1 else 0,if f.2=1 then 1 else 0,if (j,l)=(0,0) then 1 else 0]
  booleanSignedExprEval input (q1NodalNewNodeEntryQuotientExpr q s)

def q1NodalNewNodeEntryNodeBound (N p : ℕ) : ℕ :=
  let q := q1NodalNewNodeEntryPrecision N p
  let s := q1NodalNewNodeEntryScaleBits p
  2*q1CosWordNodeBound N N.size q+6*N.size+2+
    booleanSignedExprBudget (q+1) (q1NodalNewNodeEntryExpr q s)

/-- Padding of the independently defined original R block, in physical parity order.
This does not define R or the original assembled J from the new expression. -/
noncomputable def q1NodalNewNodePaddedRationalLiftBlock (N : ℕ) [NeZero N]
    (k : Fin N × Fin N) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun e f => if f=(0,1) then q1NodalNewNodeRationalLiftBlock N k e 0
    else if f=(1,0) then q1NodalNewNodeRationalLiftBlock N k e 1
    else if f=(1,1) then q1NodalNewNodeRationalLiftBlock N k e 2 else 0

end QuantumAlgorithmResearch.RitzQuantumAccess

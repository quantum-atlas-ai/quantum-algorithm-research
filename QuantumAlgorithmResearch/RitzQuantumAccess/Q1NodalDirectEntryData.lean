import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyRitzThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitzData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMeanData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpressionData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! One actual raw-frequency direct-D threshold DAG.
Selected normalization128 follows from raw
entry divided by32 and the existing four-row access factor. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

abbrev Q1NodalDirectExpr := BooleanSignedExpr 7

def q1NodalDirectEntryPrecision (N p : ℕ) : ℕ := p+4*N.size+16
def q1NodalDirectEntryScaleBits (p : ℕ) : ℕ := p+8
def q1NodalDirectEntryThresholdBits (p : ℕ) : ℕ := p+14

def q1NodalDirectExprSub (a b : Q1NodalDirectExpr) : Q1NodalDirectExpr := .add a (.neg b)
def q1NodalDirectExprThree : Q1NodalDirectExpr := .add (.pow2 0) (.pow2 1)
def q1NodalDirectExprTwentyFour : Q1NodalDirectExpr := .add (.pow2 3) (.pow2 4)
def q1NodalDirectExprSign (i : Fin 7) : Q1NodalDirectExpr :=
  q1NodalDirectExprSub (.pow2 0) (.shift (.input i) 1)
def q1NodalDirectExprX (i : Fin 7) : Q1NodalDirectExpr :=
  .mul (q1NodalDirectExprSign i) (.input 0)
def q1NodalDirectExprY (i : Fin 7) : Q1NodalDirectExpr :=
  .mul (q1NodalDirectExprSign i) (.input 1)
def q1NodalDirectExprEqBit (i j : Fin 7) : Q1NodalDirectExpr :=
  .add (q1NodalDirectExprSub (q1NodalDirectExprSub (.pow2 0) (.input i)) (.input j))
    (.shift (.mul (.input i) (.input j)) 1)
def q1NodalDirectExprDelta : Q1NodalDirectExpr :=
  .mul (q1NodalDirectExprEqBit 2 4) (q1NodalDirectExprEqBit 3 5)
def q1NodalDirectExprM (q : ℕ) : Q1NodalDirectExpr :=
  q1NodalDirectExprSub
    (q1NodalDirectExprSub
      (q1NodalDirectExprSub (.pow2 (2*q+2)) (.shift (q1NodalDirectExprX 2) q))
      (.shift (q1NodalDirectExprY 3) q))
    (.shift (.mul (q1NodalDirectExprX 2) (q1NodalDirectExprY 3)) 1)
def q1NodalDirectExprV (q : ℕ) (i j : Fin 7) : Q1NodalDirectExpr :=
  .mul (.add (.pow2 q) (q1NodalDirectExprX i))
    (.add (.pow2 q) (q1NodalDirectExprY j))
def q1NodalDirectExprA (q : ℕ) (i : Fin 7) : Q1NodalDirectExpr :=
  q1NodalDirectExprSub (.pow2 (2*q)) (.mul (.input i) (.input i))
def q1NodalDirectExprG (q : ℕ) : Q1NodalDirectExpr :=
  q1NodalDirectExprSub
    (.mul q1NodalDirectExprThree
      (.shift (.add (q1NodalDirectExprA q 0) (q1NodalDirectExprA q 1)) (2*q)))
    (.shift (.mul (q1NodalDirectExprA q 0) (q1NodalDirectExprA q 1)) 2)
def q1NodalDirectExprP (q : ℕ) : Q1NodalDirectExpr :=
  q1NodalDirectExprSub
    (.mul q1NodalDirectExprTwentyFour
      (.mul q1NodalDirectExprDelta (.shift (q1NodalDirectExprG q) (2*q))))
    (.mul q1NodalDirectExprThree
      (.mul (q1NodalDirectExprM q)
        (.mul (q1NodalDirectExprV q 2 3) (q1NodalDirectExprV q 4 5))))
def q1NodalDirectExprZeroP : Q1NodalDirectExpr :=
  .mul q1NodalDirectExprDelta
    (q1NodalDirectExprSub (.add (.shift (.input 2) 1) (.shift (.input 3) 1))
      (.mul (.input 2) (.input 3)))
def q1NodalDirectExprSelect (a b : Q1NodalDirectExpr) : Q1NodalDirectExpr :=
  .add (.mul (q1NodalDirectExprSub (.pow2 0) (.input 6)) a) (.mul (.input 6) b)
def q1NodalDirectExprNumerator (q : ℕ) : Q1NodalDirectExpr :=
  q1NodalDirectExprSelect (q1NodalDirectExprP q) q1NodalDirectExprZeroP
def q1NodalDirectExprDenominator (q : ℕ) : Q1NodalDirectExpr :=
  q1NodalDirectExprSelect
    (.shift (.mul (q1NodalDirectExprM q) (q1NodalDirectExprG q)) 4) (.pow2 3)
def q1NodalDirectEntryQuotientExpr (q s : ℕ) : Q1NodalDirectExpr :=
  .ratio (.shift (q1NodalDirectExprNumerator q) s) (q1NodalDirectExprDenominator q)
def q1NodalDirectEntryExpr (q s : ℕ) : Q1NodalDirectExpr :=
  .add (q1NodalDirectEntryQuotientExpr q s) (.pow2 (s+5))

/-- Retain both actual cosine computations, append the original joint-zero bit. -/
def q1NodalDirectEntryPrefix (N n q : ℕ) :
    BooleanDAGWord (q1FrequencyRitzInputWidth n) 1 :=
  let p := q1FrequencyRitzPrefix N n q
  let h := q1CosWordNonzeroKernel (2*n)
  let source : Fin (2*(2*n)) → Fin (q1FrequencyRitzInputWidth n+p.nodes) :=
    booleanRootPair (2*n) (fun _ => p.zero)
      (fun j => ⟨j.val,by have := j.isLt; dsimp [q1FrequencyRitzInputWidth]; omega⟩)
  let u := booleanDAGAppendWord p.graph source h
  ⟨u.nodes+1,u.graph.snoc (.neg (u.output 0)),
    (fun _ => ⟨q1FrequencyRitzInputWidth n+u.nodes,by omega⟩),Fin.castSucc u.zero⟩

def q1NodalDirectEntryOldLift (N n q : ℕ) :
    Fin (q1FrequencyRitzInputWidth n+(q1FrequencyRitzPrefix N n q).nodes) →
      Fin (q1FrequencyRitzInputWidth n+(q1NodalDirectEntryPrefix N n q).nodes) :=
  Fin.castLE (by
    change q1FrequencyRitzInputWidth n+(q1FrequencyRitzPrefix N n q).nodes ≤
      q1FrequencyRitzInputWidth n+((q1FrequencyRitzPrefix N n q).nodes+
        (q1CosWordNonzeroKernel (2*n)).nodes+1)
    omega)

/-- Seven signed words are views of retained cosine outputs and original bits.
The four entry bits have the existing(e1,e2,f1,f2) order. -/
def q1NodalDirectEntryExprSource (N n q : ℕ) :
    Fin (7*((q+1)+1)) →
      Fin (q1FrequencyRitzInputWidth n+(q1NodalDirectEntryPrefix N n q).nodes) :=
  let p := q1NodalDirectEntryPrefix N n q
  let lift := q1NodalDirectEntryOldLift N n q
  fun j =>
    let word := j.val/(q+2)
    let bit := j.val%(q+2)
    if hcos : word<2 then
      lift (q1FrequencyRitzSource N n q ⟨word*(q+2)+bit,by
        have hb := Nat.mod_lt j.val (by omega : 0<q+2)
        have hw : word ≤ 1 := by omega
        have hm := Nat.mul_le_mul_right (q+2) hw
        change bit<q+2 at hb
        dsimp only [q1CosScalarInputWidth]
        omega⟩)
    else if he : word<6 then
      if bit=0 then
        ⟨2*n+(word-2),by dsimp [q1FrequencyRitzInputWidth]; omega⟩ else p.zero
    else if bit=0 then p.output 0 else p.zero

def q1NodalDirectEntryFullProgram (N p : ℕ) :
    BooleanDAGWord (q1FrequencyRitzInputWidth N.size)
      (booleanSignedExprWidth (q1NodalDirectEntryPrecision N p+1)
        (q1NodalDirectEntryExpr (q1NodalDirectEntryPrecision N p)
          (q1NodalDirectEntryScaleBits p))+1) :=
  let q := q1NodalDirectEntryPrecision N p
  let s := q1NodalDirectEntryScaleBits p
  booleanDAGAppendWord (q1NodalDirectEntryPrefix N N.size q).graph
    (q1NodalDirectEntryExprSource N N.size q)
    (booleanSignedExprProgram (q+1) (q1NodalDirectEntryExpr q s))

/-- Low magnitude bits are selected in the comparator's actual MSB convention.
No-wrap/nonnegative threshold correctness is a proof obligation on valid labels. -/
def q1NodalDirectEntryProgram (N p : ℕ) :
    BooleanDAGWord (q1FrequencyRitzInputWidth N.size) (q1NodalDirectEntryThresholdBits p) :=
  let u := q1NodalDirectEntryFullProgram N p
  ⟨u.nodes,u.graph,(fun j => u.output (Fin.castSucc ⟨(Fin.rev j).val,by
    apply Nat.lt_of_lt_of_le (Fin.rev j).isLt
    change p+14 ≤ max
      (booleanSignedExprWidth (q1NodalDirectEntryPrecision N p+1)
        (q1NodalDirectEntryQuotientExpr (q1NodalDirectEntryPrecision N p) (p+8)))
      (p+14)+1
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)⟩)),u.zero⟩

def q1NodalDirectEntryResult (N p : ℕ)
    (x : Reg (q1FrequencyRitzInputWidth N.size)) : Reg (q1NodalDirectEntryThresholdBits p) :=
  let P := q1NodalDirectEntryProgram N p
  fun j => booleanDAGValue P.graph x (P.output j)

/-- Exact integer specification, with actual cosine numerators and safezero8. -/
def q1NodalDirectEntryInteger (N : ℕ) [NeZero N] (p : ℕ)
    (j l : Fin N) (e f : Fin 2 × Fin 2) : ℤ :=
  let q := q1NodalDirectEntryPrecision N p
  let s := q1NodalDirectEntryScaleBits p
  let C1 := q1AngleCosineNumerator N j q q q
  let C2 := q1AngleCosineNumerator N l q q q
  let input : Fin 7 → ℤ := ![C1,C2,if e.1=1 then 1 else 0,if e.2=1 then 1 else 0,
    if f.1=1 then 1 else 0,if f.2=1 then 1 else 0,if (j,l)=(0,0) then 1 else 0]
  booleanSignedExprEval input (q1NodalDirectEntryQuotientExpr q s)

def q1NodalDirectEntryNodeBound (N p : ℕ) : ℕ :=
  let q := q1NodalDirectEntryPrecision N p
  let s := q1NodalDirectEntryScaleBits p
  2*q1CosWordNodeBound N N.size q+6*N.size+2+
    booleanSignedExprBudget (q+1) (q1NodalDirectEntryExpr q s)

end QuantumAlgorithmResearch.RitzQuantumAccess

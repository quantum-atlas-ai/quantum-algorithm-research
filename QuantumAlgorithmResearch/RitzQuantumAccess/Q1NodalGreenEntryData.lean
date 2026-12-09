import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosWordData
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

/-! Two actual cosine producers and one safe
floor ratio for the original reduced Green diagonal. No caller supplies cosines,
mu, N², a correct graph, or a numerical threshold. The N² source word is a view
of two actual constant nodes; its classical binary factory cost is not claimed. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram

abbrev Q1NodalGreenExpr := BooleanSignedExpr 6

def q1NodalGreenEntryPrecision (N p : ℕ) : ℕ := p+2*N.size+8
def q1NodalGreenEntryScaleBits (p : ℕ) : ℕ := p+2
def q1NodalGreenEntryThresholdBits (p : ℕ) : ℕ := p+3

def q1NodalGreenInputWidth (n : ℕ) : ℕ := 2*n+2

def q1NodalGreenFrequency (n : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (a : Fin 2) : Reg n :=
  fun i => x ⟨a.val*n+i.val, by
    have := a.isLt; have := i.isLt; dsimp [q1NodalGreenInputWidth]; nlinarith⟩

def q1NodalGreenAlias (n : ℕ) (x : Reg (q1NodalGreenInputWidth n)) (a : Fin 2) : Bool :=
  x ⟨2*n+a.val, by have := a.isLt; dsimp [q1NodalGreenInputWidth]; omega⟩

def q1NodalGreenInput (N : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) :
    Reg (q1NodalGreenInputWidth N.size) := fun i =>
  if hi : i.val<N.size then booleanWordEncode N.size j.val ⟨i.val,hi⟩
  else if hi : i.val<2*N.size then booleanWordEncode N.size l.val ⟨i.val-N.size,by omega⟩
  else if i.val=2*N.size then decide (e.1=1) else decide (e.2=1)

def q1NodalGreenPrefix0 (N n q : ℕ) :
    BooleanDAGWord (q1NodalGreenInputWidth n) (q+2) :=
  booleanDAGAppendWord (.nil : BooleanDAG (q1NodalGreenInputWidth n) 0)
    (fun i => ⟨i.val,by have := i.isLt; dsimp [q1NodalGreenInputWidth]; omega⟩)
    (q1CosWordProgram N n q)

attribute [local irreducible] q1NodalGreenPrefix0

def q1NodalGreenCosPrefix (N n q : ℕ) :
    BooleanDAGWord (q1NodalGreenInputWidth n) (q+2) :=
  booleanDAGAppendWord (q1NodalGreenPrefix0 N n q).graph
    (fun i => ⟨n+i.val,by have := i.isLt; dsimp [q1NodalGreenInputWidth]; omega⟩)
    (q1CosWordProgram N n q)

attribute [local irreducible] q1NodalGreenCosPrefix

/-- A zero test of all actual frequency and alias bits, not the coarse bits alone. -/
def q1NodalGreenZeroPrefix (N n q : ℕ) :
    BooleanDAGWord (q1NodalGreenInputWidth n) 1 :=
  let P := q1NodalGreenCosPrefix N n q
  booleanDAGAppendWord P.graph
    (booleanRootPair (q1NodalGreenInputWidth n) (fun _ => P.zero)
      (fun i => ⟨i.val,by have := i.isLt; omega⟩))
    (q1CosWordNonzeroKernel (q1NodalGreenInputWidth n))

attribute [local irreducible] q1NodalGreenZeroPrefix

/-- Retain finezero as output; append an actual true node for the N² literal view. -/
def q1NodalGreenEntryPrefix (N n q : ℕ) :
    BooleanDAGWord (q1NodalGreenInputWidth n) 1 :=
  let U := q1NodalGreenZeroPrefix N n q
  ⟨U.nodes+2,(U.graph.snoc (.neg (U.output 0))).snoc (.constant true),
    (fun _ => ⟨q1NodalGreenInputWidth n+U.nodes,by omega⟩),
    Fin.castSucc (Fin.castSucc U.zero)⟩

attribute [local irreducible] q1NodalGreenEntryPrefix

def q1NodalGreenEntryOne (N n q : ℕ) :
    Fin (q1NodalGreenInputWidth n+(q1NodalGreenEntryPrefix N n q).nodes) :=
  ⟨q1NodalGreenInputWidth n+(q1NodalGreenZeroPrefix N n q).nodes+1,by
    unfold q1NodalGreenEntryPrefix
    change q1NodalGreenInputWidth n+(q1NodalGreenZeroPrefix N n q).nodes+1 <
      q1NodalGreenInputWidth n+((q1NodalGreenZeroPrefix N n q).nodes+2)
    omega⟩

def q1NodalGreenExprSub (a b : Q1NodalGreenExpr) : Q1NodalGreenExpr := .add a (.neg b)
def q1NodalGreenExprSign (i : Fin 6) : Q1NodalGreenExpr :=
  q1NodalGreenExprSub (.pow2 0) (.shift (.input i) 1)
def q1NodalGreenExprX : Q1NodalGreenExpr := .mul (q1NodalGreenExprSign 2) (.input 0)
def q1NodalGreenExprY : Q1NodalGreenExpr := .mul (q1NodalGreenExprSign 3) (.input 1)
def q1NodalGreenExprM (q : ℕ) : Q1NodalGreenExpr :=
  q1NodalGreenExprSub
    (q1NodalGreenExprSub (.pow2 (2*q+2))
      (.shift (.add q1NodalGreenExprX q1NodalGreenExprY) q))
    (.shift (.mul q1NodalGreenExprX q1NodalGreenExprY) 1)
def q1NodalGreenExprActive : Q1NodalGreenExpr :=
  q1NodalGreenExprSub (.pow2 0) (.input 4)
def q1NodalGreenEntryQuotientExpr (q s : ℕ) : Q1NodalGreenExpr :=
  .ratio
    (.mul q1NodalGreenExprActive (.shift (.add (.pow2 0) (.pow2 1)) (2*q+s)))
    (.add (.shift (.mul q1NodalGreenExprActive (.mul (.input 5) (q1NodalGreenExprM q))) 3)
      (.input 4))
def q1NodalGreenEntryExpr (q s : ℕ) : Q1NodalGreenExpr :=
  .add (q1NodalGreenEntryQuotientExpr q s) (.pow2 s)

/-- Six signed words: five actual dynamic values and one static N² view.
The literal selects only real false/true nodes, never a numerical input oracle. -/
def q1NodalGreenEntryExprSource (N n q : ℕ) :
    Fin (6*(q+2)) → Fin (q1NodalGreenInputWidth n+(q1NodalGreenEntryPrefix N n q).nodes) :=
  let P := q1NodalGreenEntryPrefix N n q
  let C := q1NodalGreenCosPrefix N n q
  let F := q1NodalGreenPrefix0 N n q
  let liftC : Fin (q1NodalGreenInputWidth n+C.nodes) →
      Fin (q1NodalGreenInputWidth n+P.nodes) :=
    Fin.castLE (by
      dsimp only [P]
      unfold q1NodalGreenEntryPrefix q1NodalGreenZeroPrefix
      change q1NodalGreenInputWidth n+C.nodes ≤ q1NodalGreenInputWidth n+
        (C.nodes+(q1CosWordNonzeroKernel (q1NodalGreenInputWidth n)).nodes+2)
      omega)
  let liftF : Fin (q1NodalGreenInputWidth n+F.nodes) →
      Fin (q1NodalGreenInputWidth n+P.nodes) :=
    Fin.castLE (by
      dsimp only [P]
      unfold q1NodalGreenEntryPrefix q1NodalGreenZeroPrefix q1NodalGreenCosPrefix
      change q1NodalGreenInputWidth n+F.nodes ≤ q1NodalGreenInputWidth n+
        (F.nodes+(q1CosWordProgram N n q).nodes+
          (q1CosWordNonzeroKernel (q1NodalGreenInputWidth n)).nodes+2)
      omega)
  fun i =>
    let word := i.val/(q+2)
    let bit := i.val%(q+2)
    if word=0 then liftF (F.output ⟨bit,Nat.mod_lt _ (by omega)⟩)
    else if word=1 then liftC (C.output ⟨bit,Nat.mod_lt _ (by omega)⟩)
    else if h : word<4 then
      if bit=0 then ⟨2*n+(word-2),by
        dsimp [q1NodalGreenInputWidth]; omega⟩ else P.zero
    else if word=4 then if bit=0 then P.output 0 else P.zero
    else if hb : bit<q+1 then
      if booleanWordEncode (q+1) (N*N) ⟨bit,hb⟩ then q1NodalGreenEntryOne N n q else P.zero
    else P.zero


def q1NodalGreenEntryFullProgram (N p : ℕ) :
    BooleanDAGWord (q1NodalGreenInputWidth N.size)
      (booleanSignedExprWidth (q1NodalGreenEntryPrecision N p+1)
        (q1NodalGreenEntryExpr (q1NodalGreenEntryPrecision N p)
          (q1NodalGreenEntryScaleBits p))+1) :=
  let q := q1NodalGreenEntryPrecision N p
  booleanDAGAppendWord (q1NodalGreenEntryPrefix N N.size q).graph
    (q1NodalGreenEntryExprSource N N.size q)
    (booleanSignedExprProgram (q+1) (q1NodalGreenEntryExpr q (q1NodalGreenEntryScaleBits p)))

attribute [local irreducible] q1NodalGreenEntryFullProgram

def q1NodalGreenEntryProgram (N p : ℕ) :
    BooleanDAGWord (q1NodalGreenInputWidth N.size) (q1NodalGreenEntryThresholdBits p) :=
  let U := q1NodalGreenEntryFullProgram N p
  ⟨U.nodes,U.graph,(fun i => U.output (Fin.castSucc ⟨(Fin.rev i).val,by
    apply Nat.lt_of_lt_of_le (Fin.rev i).isLt
    change p+3 ≤ max
      (booleanSignedExprWidth (q1NodalGreenEntryPrecision N p+1)
        (q1NodalGreenEntryQuotientExpr (q1NodalGreenEntryPrecision N p)
          (q1NodalGreenEntryScaleBits p))) (p+3)+1
    exact (Nat.le_max_right _ _).trans (Nat.le_succ _)⟩)),U.zero⟩

attribute [local irreducible] q1NodalGreenEntryProgram

def q1NodalGreenEntryResult (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) :
    Reg (q1NodalGreenEntryThresholdBits p) :=
  let P := q1NodalGreenEntryProgram N p
  fun i => booleanDAGValue P.graph x (P.output i)

def q1NodalGreenEntryFullValue (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) : ℤ :=
  let P := q1NodalGreenEntryFullProgram N p
  let W := booleanSignedExprWidth (q1NodalGreenEntryPrecision N p+1)
    (q1NodalGreenEntryExpr (q1NodalGreenEntryPrecision N p) (q1NodalGreenEntryScaleBits p))
  booleanWordSignedValue W (fun i => booleanDAGValue P.graph x (P.output i.castSucc))
    (booleanDAGValue P.graph x (P.output (Fin.last W)))

/-- Total integer specification of the same raw input, including off-grid words. -/
def q1NodalGreenEntryIntegerRaw (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) : ℤ :=
  let q := q1NodalGreenEntryPrecision N p
  let c1 := q1CosWordExpected N N.size q (q1NodalGreenFrequency N.size x 0)
  let c2 := q1CosWordExpected N N.size q (q1NodalGreenFrequency N.size x 1)
  let b1 : ℤ := if q1NodalGreenAlias N.size x 0 then 1 else 0
  let b2 : ℤ := if q1NodalGreenAlias N.size x 1 then 1 else 0
  let z : ℤ := if booleanWordLSBValue (q1NodalGreenInputWidth N.size) x=0 then 1 else 0
  booleanSignedExprEval ![c1,c2,b1,b2,z,(N*N:ℤ)]
    (q1NodalGreenEntryQuotientExpr q (q1NodalGreenEntryScaleBits p))

def q1NodalGreenEntryInteger (N p : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) : ℤ :=
  q1NodalGreenEntryIntegerRaw N p (q1NodalGreenInput N j l e)

/-- Canonical comparator MSB word, used only as a mathematical output label. -/
def q1NodalGreenThresholdWord (s : ℕ) (z : ℤ) : Reg (s+1) :=
  (bitVecEquiv (s+1)).symm ⟨(z+(2:ℤ)^s).toNat % 2^(s+1),
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

noncomputable def q1NodalGreenScalar (N : ℕ) [NeZero N] (j l : Fin N)
    (e : Fin 2 × Fin 2) : ℝ :=
  if (j,l)=(0,0) ∧ e=(0,0) then 0 else
    q1RitzMeshScale N / q1NodalAliasMu (q1AliasCos N j) (q1AliasCos N l) e

def q1NodalGreenEntryNodeBound (N p : ℕ) : ℕ :=
  let q := q1NodalGreenEntryPrecision N p
  2*q1CosWordNodeBound N N.size q+6*N.size+9+
    booleanSignedExprBudget (q+1) (q1NodalGreenEntryExpr q (q1NodalGreenEntryScaleBits p))

end QuantumAlgorithmResearch.RitzQuantumAccess

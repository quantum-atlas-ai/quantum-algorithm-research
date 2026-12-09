import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpressionData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncodingData
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicModel
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivisionData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! One actual fraction-free Taylor step on raw signed words.
The scale is a static literal represented by two genuine constant wires.
The retained-state loop is a separate consumer of this arithmetic graph. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators
set_option autoImplicit false

def q1TaylorStepScale (D j : ℕ) : ℕ := (j+1)*D
def q1TaylorStepOperandWidth (w D j : ℕ) : ℕ := max w (q1TaylorStepScale D j).size+1
def q1TaylorStepWidth (w D j : ℕ) : ℕ := 2*q1TaylorStepOperandWidth w D j+2
def q1TaylorStepExpr (s : Fin 5) : BooleanSignedExpr 8 :=
  if s=0 then .add (.mul (.input 2) (.input 0)) (.neg (.mul (.input 3) (.input 1)))
  else if s=1 then .add (.mul (.input 2) (.input 1)) (.mul (.input 3) (.input 0))
  else if s=2 then .mul (.input 7) (.add (.input 4) (.input 2))
  else if s=3 then .mul (.input 7) (.add (.input 5) (.input 3))
  else .mul (.input 7) (.input 6)
private theorem ts_width (E : ℕ) (s : Fin 5) : booleanSignedExprWidth E (q1TaylorStepExpr s) ≤ 2*E+2 := by
  fin_cases s <;> simp [q1TaylorStepExpr,booleanSignedExprWidth] <;> omega

def q1TaylorStepCorePrefix (E : ℕ) : (t : ℕ) → t≤5 → BooleanDAGWord (8*(E+1)) (t*(2*E+3))
  | 0,_ => ⟨1,.snoc .nil (.constant false),(fun j => False.elim (by have := j.isLt; omega)),⟨8*(E+1),by omega⟩⟩
  | t+1,ht =>
    let p := q1TaylorStepCorePrefix E t (by omega)
    let e := q1TaylorStepExpr ⟨t,by omega⟩
    let h := booleanSignedExprProgram E e
    let u := booleanDAGAppendWord p.graph (fun j => ⟨j.val,by have := j.isLt; omega⟩) h
    let old := fun j => Fin.castLE (by change 8*(E+1)+p.nodes ≤ 8*(E+1)+(p.nodes+h.nodes); omega) (p.output j)
    let word := booleanSignedWordPadTo (booleanSignedExprWidth E e) (2*E+2) (ts_width E ⟨t,by omega⟩) u.zero u.output
    ⟨u.nodes,u.graph,(fun j => if hj : j.val<t*(2*E+3) then old ⟨j.val,hj⟩
      else word ⟨j.val-t*(2*E+3),by have := j.isLt; simp only [Nat.add_mul,one_mul] at this; omega⟩),
      Fin.castLE (by change 8*(E+1)+p.nodes ≤ 8*(E+1)+(p.nodes+h.nodes); omega) p.zero⟩
def q1TaylorStepCoreProgram (E : ℕ) : BooleanDAGWord (8*(E+1)) (5*(2*E+3)) :=
  q1TaylorStepCorePrefix E 5 (by omega)

def q1TaylorStepStart (w : ℕ) : BooleanDAGWord (7*(w+1)) 0 :=
  ⟨2,((.nil : BooleanDAG (7*(w+1)) 0).snoc (.constant false)).snoc (.constant true),Fin.elim0,⟨7*(w+1),by omega⟩⟩
def q1TaylorStepSource (w D j : ℕ) : Fin (8*(q1TaylorStepOperandWidth w D j+1)) → Fin (7*(w+1)+2) := fun k =>
  let E := q1TaylorStepOperandWidth w D j
  let s := k.val/(E+1)
  let t := k.val%(E+1)
  let zero : Fin (7*(w+1)+2) := ⟨7*(w+1),by omega⟩
  let one : Fin (7*(w+1)+2) := ⟨7*(w+1)+1,by omega⟩
  if hs : s<7 then
    let a : Fin (w+1) → Fin (7*(w+1)+2) := fun l => ⟨s*(w+1)+l.val,by have := l.isLt; nlinarith⟩
    booleanSignedWordPadTo w E (by dsimp [E,q1TaylorStepOperandWidth]; omega) zero a ⟨t,Nat.mod_lt _ (by omega)⟩
  else if ht : t<E then if booleanWordEncode E (q1TaylorStepScale D j) ⟨t,ht⟩ then one else zero
  else zero

def q1TaylorStepProgram (w D j : ℕ) : BooleanDAGWord (7*(w+1)) (5*(q1TaylorStepWidth w D j+1)) :=
  let p := q1TaylorStepStart w
  let h := q1TaylorStepCoreProgram (q1TaylorStepOperandWidth w D j)
  let u := booleanDAGAppendWord p.graph (q1TaylorStepSource w D j) h
  ⟨u.nodes,u.graph,u.output,Fin.castLE (by change 7*(w+1)+2 ≤ 7*(w+1)+(2+h.nodes); omega) p.zero⟩
def q1TaylorStepResult (w D j : ℕ) (x : Reg (7*(w+1))) : Reg (5*(q1TaylorStepWidth w D j+1)) :=
  let P := q1TaylorStepProgram w D j
  fun k => booleanDAGValue P.graph x (P.output k)
def q1TaylorStepValue (w D j : ℕ) (x : Reg (7*(w+1))) (s : Fin 5) : ℤ :=
  let U := q1TaylorStepWidth w D j
  let a : Reg (U+1) := fun k => q1TaylorStepResult w D j x ⟨s.val*(U+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩
  booleanWordSignedValue U (fun k => a k.castSucc) (a (Fin.last U))
def q1TaylorStepInputValue (w : ℕ) (x : Reg (7*(w+1))) (s : Fin 7) : ℤ :=
  booleanSignedExprInputValue w x s

def q1TaylorStepExpected (D j : ℕ) (v : Fin 7 → ℤ) : Fin 5 → ℤ :=
  ![v 2*v 0-v 3*v 1,v 2*v 1+v 3*v 0,
    (q1TaylorStepScale D j:ℤ)*(v 4+v 2),(q1TaylorStepScale D j:ℤ)*(v 5+v 3),
    (q1TaylorStepScale D j:ℤ)*v 6]
def q1TaylorStepNodeBound (w D j : ℕ) : ℕ := 2048*(q1TaylorStepWidth w D j+1)^2+3

def q1TaylorStepRunInput (w : ℕ) (x : GaussianDyadicScalar) (D j : ℕ) : Reg (7*(w+1)) :=
  let r := gaussianExpIntegerRun x D j
  let v : Fin 7 → ℤ := ![x.1,x.2,r.power.1,r.power.2,r.numerator.1,r.numerator.2,(r.denominator:ℤ)]
  fun k =>
    let s : Fin 7 := ⟨k.val/(w+1),by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<w+1)).mpr
      have := k.isLt
      nlinarith⟩
    let t := k.val%(w+1)
    if ht : t<w then booleanWordEncode w (v s).natAbs ⟨t,ht⟩ else decide (v s<0)
def q1TaylorStepRunExpected (x : GaussianDyadicScalar) (D j : ℕ) : Fin 5 → ℤ :=
  let r := gaussianExpIntegerRun x D (j+1)
  ![r.power.1,r.power.2,r.numerator.1,r.numerator.2,(r.denominator:ℤ)]

end QuantumAlgorithmResearch.RitzQuantumAccess

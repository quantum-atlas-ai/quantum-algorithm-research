import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpressionData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurInverseData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivisionData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Actual Schur inverse words from six original scalar words

Finite expressions form the Schur matrix, adjugate and determinant, then execute
nine signed-denominator quotients. No intermediate integer result is re-encoded.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped BigOperators
set_option autoImplicit false

def q1SchurDenominatorExpr (q : ℕ) : BooleanSignedExpr 6 :=
  .shift (.add (.input 0) (.input 1)) (3*q)

def q1SchurMatrixExpr (q : ℕ) : Matrix (Fin 3) (Fin 3) (BooleanSignedExpr 6) :=
  let p₁ : BooleanSignedExpr 6 := .input 0
  let p₂ : BooleanSignedExpr 6 := .input 1
  let r₁ : BooleanSignedExpr 6 := .input 2
  let r₂ : BooleanSignedExpr 6 := .input 3
  let s₁ : BooleanSignedExpr 6 := .input 4
  let s₂ : BooleanSignedExpr 6 := .input 5
  let P : BooleanSignedExpr 6 := .add p₁ p₂
  let common : BooleanSignedExpr 6 := .shift P (2*q)
  let pp : BooleanSignedExpr 6 := .mul p₁ p₂
  let a : BooleanSignedExpr 6 := .add (.mul (.add p₁ s₂) common) (.mul pp (.mul r₂ r₂))
  let b : BooleanSignedExpr 6 := .neg (.mul pp (.mul r₁ r₂))
  let c : BooleanSignedExpr 6 := .mul (.mul p₁ r₁) (.shift P q)
  let f : BooleanSignedExpr 6 := .add (.mul (.add s₁ p₂) common) (.mul pp (.mul r₁ r₁))
  let g : BooleanSignedExpr 6 := .mul (.mul p₂ r₂) (.shift P q)
  let h : BooleanSignedExpr 6 := .add (.mul (.add s₁ s₂) common) (.mul (.add (.mul p₁ (.mul r₁ r₁)) (.mul p₂ (.mul r₂ r₂))) P)
  !![a,b,c;b,f,g;c,g,h]

def q1AdjugateExpr {r : ℕ} (M : Matrix (Fin 3) (Fin 3) (BooleanSignedExpr r)) :
    Matrix (Fin 3) (Fin 3) (BooleanSignedExpr r) :=
  let c₀₀ : BooleanSignedExpr r := .add (.mul (M 1 1) (M 2 2)) (.neg (.mul (M 1 2) (M 2 1)))
  let c₀₁ : BooleanSignedExpr r := .add (.mul (M 1 2) (M 2 0)) (.neg (.mul (M 1 0) (M 2 2)))
  let c₀₂ : BooleanSignedExpr r := .add (.mul (M 1 0) (M 2 1)) (.neg (.mul (M 1 1) (M 2 0)))
  let c₁₀ : BooleanSignedExpr r := .add (.mul (M 0 2) (M 2 1)) (.neg (.mul (M 0 1) (M 2 2)))
  let c₁₁ : BooleanSignedExpr r := .add (.mul (M 0 0) (M 2 2)) (.neg (.mul (M 0 2) (M 2 0)))
  let c₁₂ : BooleanSignedExpr r := .add (.mul (M 0 1) (M 2 0)) (.neg (.mul (M 0 0) (M 2 1)))
  let c₂₀ : BooleanSignedExpr r := .add (.mul (M 0 1) (M 1 2)) (.neg (.mul (M 0 2) (M 1 1)))
  let c₂₁ : BooleanSignedExpr r := .add (.mul (M 0 2) (M 1 0)) (.neg (.mul (M 0 0) (M 1 2)))
  let c₂₂ : BooleanSignedExpr r := .add (.mul (M 0 0) (M 1 1)) (.neg (.mul (M 0 1) (M 1 0)))
  !![c₀₀,c₁₀,c₂₀;c₀₁,c₁₁,c₂₁;c₀₂,c₁₂,c₂₂]

def q1DeterminantExpr {r : ℕ} (M : Matrix (Fin 3) (Fin 3) (BooleanSignedExpr r)) : BooleanSignedExpr r :=
  let A := q1AdjugateExpr M
  .add (.add (.mul (M 0 0) (A 0 0)) (.mul (M 0 1) (A 1 0))) (.mul (M 0 2) (A 2 0))

def q1SchurInverseExpr (q d : ℕ) (s : Fin 9) : BooleanSignedExpr 6 :=
  let M := q1SchurMatrixExpr q
  let A := q1AdjugateExpr M
  let i : Fin 3 := ⟨s.val/3,by have := s.isLt; omega⟩
  let j : Fin 3 := ⟨s.val%3,Nat.mod_lt _ (by omega)⟩
  .ratio (.mul (.shift (q1SchurDenominatorExpr q) d) (A i j)) (q1DeterminantExpr M)

def q1SchurInverseWordWidth (w q d : ℕ) : ℕ :=
  Finset.univ.sup (fun s : Fin 9 => booleanSignedExprWidth w (q1SchurInverseExpr q d s))

def q1SchurInverseExprSize (q d : ℕ) : ℕ :=
  ∑ s : Fin 9, booleanSignedExprSize (q1SchurInverseExpr q d s)

def q1SchurInverseWordsPrefix (w q d : ℕ) : (t : ℕ) → t ≤ 9 →
    BooleanDAGWord (6*(w+1)) (t*(q1SchurInverseWordWidth w q d+1))
  | 0, _ => ⟨1,.snoc .nil (.constant false),(fun j => False.elim (by have := j.isLt; omega)),⟨6*(w+1),by omega⟩⟩
  | t+1, ht =>
    let U := q1SchurInverseWordWidth w q d
    let p := q1SchurInverseWordsPrefix w q d t (by omega)
    let s : Fin 9 := ⟨t,by omega⟩
    let e := q1SchurInverseExpr q d s
    let h := booleanSignedExprProgram w e
    let u := booleanDAGAppendWord p.graph (fun j => ⟨j.val,by have := j.isLt; omega⟩) h
    let old : Fin (t*(U+1)) → Fin (6*(w+1)+u.nodes) := fun j =>
      Fin.castLE (by change 6*(w+1)+p.nodes ≤ 6*(w+1)+(p.nodes+h.nodes); omega) (p.output j)
    let hw : booleanSignedExprWidth w e ≤ U :=
      Finset.le_sup (f := fun k : Fin 9 => booleanSignedExprWidth w (q1SchurInverseExpr q d k)) (Finset.mem_univ s)
    let word := booleanSignedWordPadTo (booleanSignedExprWidth w e) U hw u.zero u.output
    ⟨u.nodes,u.graph,(fun j => if hj : j.val < t*(U+1) then old ⟨j.val,hj⟩
      else word ⟨j.val-t*(U+1),by
        have := j.isLt
        change j.val < (t+1)*(U+1) at this
        have htotal : j.val < t*(U+1)+(U+1) := by
          simpa only [Nat.add_mul,one_mul] using this
        omega⟩),
      Fin.castLE (by change 6*(w+1)+p.nodes ≤ 6*(w+1)+(p.nodes+h.nodes); omega) p.zero⟩

def q1SchurInverseWordProgram (w q d : ℕ) :
    BooleanDAGWord (6*(w+1)) (9*(q1SchurInverseWordWidth w q d+1)) :=
  q1SchurInverseWordsPrefix w q d 9 (Nat.le_refl 9)

def q1SchurInverseWordResult (w q d : ℕ) (x : Reg (6*(w+1))) : Reg (9*(q1SchurInverseWordWidth w q d+1)) :=
  let p := q1SchurInverseWordProgram w q d
  fun j => booleanDAGValue p.graph x (p.output j)

def q1SchurInverseEntrySlot (i j : Fin 3) : Fin 9 :=
  ⟨3*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩

def q1SchurInverseWordValue (w q d : ℕ) (x : Reg (6*(w+1))) (i j : Fin 3) : ℤ :=
  let U := q1SchurInverseWordWidth w q d
  let s := q1SchurInverseEntrySlot i j
  let a : Reg (U+1) := fun k => q1SchurInverseWordResult w q d x
    ⟨s.val*(U+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩
  booleanWordSignedValue U (fun k => a k.castSucc) (a (Fin.last U))

end QuantumAlgorithmResearch.RitzQuantumAccess

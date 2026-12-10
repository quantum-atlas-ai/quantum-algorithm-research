import QuantumAlgorithmResearch.MultivarNorm.SourceCertificateFilter
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra.NCResponseData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.PolyTransform26.ResidualCert
open Qatlib.Concepts.BlockEncoding.Postselection

/-! Frozen types and a complex singular source certificate with zero defect. -/
namespace Tests.MultivarNormSourceCertificate
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

example : ∀ (A B J : Type) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
    (r D : ℕ) (F : J → Matrix A B ℂ) (T : Matrix (B × Fin r) (B × Fin r) ℂ)
    (a0 : EuclideanSpace ℂ (Fin r)) (Ares : J → Matrix (Fin r) (Fin r) ℂ)
    (d : ℂ) (p : J → Fin r → ℂ) (q : NCPoly J)
    (_hT : T.PosSemidef) (_hS : (compactSourceCertificate F T a0 Ares d p).PosSemidef)
    (_hq : ∀ j w, q (j::w)=∑ t, p j t*residualCoeff a0 Ares w t)
    (_hn : ∀ w : List J, w.length=D → matrixWord Ares w=0),
    ∃ K : Matrix (B × Fin r) (B × Fin r) ℂ, Kᴴ*K=T ∧
    let Q := certificateStackedFactor K
    let Fm := fun j => F j ⊗ₖ (1 : Matrix (B × Fin r) (B × Fin r) ℂ)
    ∃ V : Matrix ((B × (B × Fin r)) ⊕ Unit) ((A × (B × Fin r)) ⊕ Unit) ℂ,
      ‖V‖ ≤ 1 ∧ V*compactSuccessorInput Fm Q=compactSuccessorOutput Q a0 Ares d p ∧
      (∀ x, V (Sum.inl x) (Sum.inr ())=compactResponse Q a0 Ares [] x) ∧
      V (Sum.inr ()) (Sum.inr ())=d ∧
      (∀ j w, (V.submatrix Sum.inl Sum.inl*Fm j).toEuclideanLin
        (compactResponse Q a0 Ares w)=compactResponse Q a0 Ares (j::w)) ∧
      (∀ w, D ≤ w.length → compactResponse Q a0 Ares w=0) ∧
      (∀ j w, q (j::w)=∑ x, (∑ y, V (Sum.inr ()) (Sum.inl y)*Fm j y x)*
        compactResponse Q a0 Ares w x) := source_certificate_response

set_option synthInstance.maxSize 512 in
example : ∀ (A B J Aux : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
    [Fintype Aux] [DecidableEq Aux]
    (r degree : ℕ) (F : J → Matrix A B ℂ) (T : Matrix (B × Fin r) (B × Fin r) ℂ)
    (a0 : EuclideanSpace ℂ (Fin r)) (Ares : J → Matrix (Fin r) (Fin r) ℂ)
    (d : ℂ) (p : J → Fin r → ℂ) (q : NCPoly J)
    (Rin : Matrix Aux (B ⊕ Unit) ℂ) (Fout : Matrix Aux (A ⊕ Unit) ℂ),
  T.PosSemidef → (compactSourceCertificate F T a0 Ares d p).PosSemidef →
  (∀ j w, q (j::w)=∑ t, p j t*residualCoeff a0 Ares w t) →
  (∀ w : List J, w.length=degree → matrixWord Ares w=0) → q []=d →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Rin → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Fout →
  ∃ K : Matrix (B × Fin r) (B × Fin r) ℂ, Kᴴ*K=T ∧
  ∃ Dgate Pgate : Matrix
    (PackingMemoryAux ((Unit ⊕ (B × Fin r)) × Aux) (B × (B × Fin r)) ⊕
      PackingMemoryAux ((Unit ⊕ (B × Fin r)) × Aux) (B × (B × Fin r)))
    (PackingMemoryAux ((Unit ⊕ (B × Fin r)) × Aux) (B × (B × Fin r)) ⊕
      PackingMemoryAux ((Unit ⊕ (B × Fin r)) × Aux) (B × (B × Fin r))) ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (Z : J → Matrix S S ℂ)
    (U : Matrix (Aux × S) (Aux × S) ℂ),
  U ∈ Matrix.unitaryGroup (Aux × S) ℂ →
  (Fout ⊗ₖ (1 : Matrix S S ℂ))ᴴ*U*(Rin ⊗ₖ (1 : Matrix S S ℂ))=packingJointBlock F Z →
  let R := packingAmplifyFrame (M := B × Fin r) Rin
  let H := compactResponse (certificateStackedFactor K) a0 Ares
  let cs := packingFeedbackWord (S := S) (packingMemoryWork (B × (B × Fin r)) R)
    (packingMemorySaved (B × (B × Fin r)) R) H degree Dgate Pgate
  let E := packingExternalFrame (S := S) (packingMemoryWork (B × (B × Fin r)) R)
  let V := oneQuerySignalRaw (packingMemoryRaw (Unit ⊕ (B × (B × Fin r)))
    (packingMemoryRaw (Unit ⊕ (B × Fin r)) U))
  ProjectedUnitaryEncoding (ncPolyEval Z q) (evaluate V cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs=2*degree+1 ∧
  adjointGateCount cs=7*degree+2 ∧
  Fintype.card
    (PackingMemoryAux ((Unit ⊕ (B × Fin r)) × Aux) (B × (B × Fin r)) ⊕
      PackingMemoryAux ((Unit ⊕ (B × Fin r)) × Aux) (B × (B × Fin r))) =
    2*(1+Fintype.card B*(Fintype.card B*r))*(1+Fintype.card B*r)*Fintype.card Aux ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
    postselectionVector (evaluate V cs) E E ψ=(ncPolyEval Z q)*ᵥψ ∧
    postselectionProbability (evaluate V cs) E E ψ=
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector ((ncPolyEval Z q)*ᵥψ)‖^2 ∧
    postselectionOutput (evaluate V cs) E E ψ=Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState ((ncPolyEval Z q)*ᵥψ) ∧
    (Qatlib.Foundations.PureStateMath.Normalized ψ → postselectionProbability (evaluate V cs) E E ψ ∈ Set.Icc (0 : ℝ) 1) ∧
    ((ncPolyEval Z q)*ᵥψ=0 → postselectionProbability (evaluate V cs) E E ψ=0 ∧
      postselectionOutput (evaluate V cs) E E ψ=none) := source_certificate_filter

end Tests.MultivarNormSourceCertificate

namespace Tests.MultivarNormSourceCertificate
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped ComplexOrder
noncomputable def row : Matrix Unit (Unit × Fin 2) ℂ := fun _ t => if t.2=0 then 1 else Complex.I
noncomputable def T : Matrix (Unit × Fin 2) (Unit × Fin 2) ℂ := rowᴴ*row
noncomputable def a0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1,0]
noncomputable def p : Unit → Fin 2 → ℂ := fun _ t => if t=0 then 1 else Complex.I
noncomputable def q : NCPoly Unit := Finsupp.single [()] 1

theorem T_psd : T.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self row
example : T ((),0) ((),1)=Complex.I := by simp [T,row,Matrix.mul_apply,Matrix.conjTranspose_apply]
example : ∃ v : Unit × Fin 2 → ℂ, v ≠ 0 ∧ T*ᵥv=0 := by
  let v : Unit × Fin 2 → ℂ := fun t => if t.2=0 then -Complex.I else 1
  refine ⟨v,?_,?_⟩
  · intro h
    have hh := congrFun h ((),1)
    simp [v] at hh
  · have hz : row*ᵥv=0 := by
      ext u
      simp [row,v,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ]
    rw [T,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]

theorem certificate_zero : compactSourceCertificate (fun (_ : Unit) => (1 : Matrix Unit Unit ℂ))
    T a0 (fun _ => 0) 0 p=0 := by
  ext i k
  rcases i with i|⟨j,s⟩ <;> rcases k with k|⟨l,t⟩
  · norm_num [compactSourceCertificate,certificateExternalRow,certificateQueryGram,certificateResidualColumns,certificateOutputRow,certificateGramPullback,T,row,a0,p,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ]
  · fin_cases t <;> norm_num [compactSourceCertificate,certificateExternalRow,certificateQueryGram,certificateResidualColumns,certificateOutputRow,certificateGramPullback,T,row,a0,p,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ]
  · fin_cases s <;> norm_num [compactSourceCertificate,certificateExternalRow,certificateQueryGram,certificateResidualColumns,certificateOutputRow,certificateGramPullback,T,row,a0,p,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ]
  · fin_cases s <;> fin_cases t <;> norm_num [compactSourceCertificate,certificateExternalRow,certificateQueryGram,certificateResidualColumns,certificateOutputRow,certificateGramPullback,T,row,a0,p,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem coefficients (j : Unit) (w : List Unit) :
    q (j::w)=∑ t, p j t*residualCoeff a0 (fun (_ : Unit) => 0) w t := by
  cases j
  cases w with
  | nil => simp [q,p,residualCoeff,a0,Fin.sum_univ_succ]
  | cons j w => simp [q,residualCoeff]
end Tests.MultivarNormSourceCertificate
#print axioms QuantumAlgorithmResearch.MultivarNorm.source_certificate_filter

namespace Tests.MultivarNormSourceCertificate
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped ComplexOrder Kronecker
abbrev TestAux := PackingMemoryAux ((Unit ⊕ (Unit × Fin 2)) × (Unit ⊕ Unit)) (Unit × (Unit × Fin 2))

set_option synthInstance.maxSize 2048 in
example : ∃ K : Matrix (Unit × Fin 2) (Unit × Fin 2) ℂ, Kᴴ*K=T ∧
    ∃ D P : Matrix (TestAux ⊕ TestAux) (TestAux ⊕ TestAux) ℂ,
    ∀ (S : Type) [Fintype S] [DecidableEq S] (Z : Unit → Matrix S S ℂ)
      (U : Matrix ((Unit ⊕ Unit) × S) ((Unit ⊕ Unit) × S) ℂ),
    U ∈ Matrix.unitaryGroup ((Unit ⊕ Unit) × S) ℂ →
    (Matrix.kronecker (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) (1 : Matrix S S ℂ) =
      packingJointBlock (fun (_ : Unit) => (1 : Matrix Unit Unit ℂ)) Z →
    let R := packingAmplifyFrame (M := Unit × Fin 2) (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ)
    let cs := packingFeedbackWord (S := S) (packingMemoryWork (Unit × (Unit × Fin 2)) R)
      (packingMemorySaved (Unit × (Unit × Fin 2)) R)
      (compactResponse (certificateStackedFactor K) a0 (fun (_ : Unit) => 0)) 1 D P
    let E := packingExternalFrame (S := S) (packingMemoryWork (Unit × (Unit × Fin 2)) R)
    let V := oneQuerySignalRaw (packingMemoryRaw (Unit ⊕ (Unit × (Unit × Fin 2)))
      (packingMemoryRaw (Unit ⊕ (Unit × Fin 2)) U))
    ProjectedUnitaryEncoding (Z ()) (evaluate V cs) E E ∧
      adjointQueryCount cs=3 ∧ adjointGateCount cs=9 := by
  have hs : (compactSourceCertificate (fun (_ : Unit) => (1 : Matrix Unit Unit ℂ)) T a0 (fun _ => 0) 0 p).PosSemidef := by
    rw [certificate_zero]
    exact Matrix.PosSemidef.zero
  have hn : ∀ w : List Unit, w.length=1 → matrixWord (fun (_ : Unit) => (0 : Matrix (Fin 2) (Fin 2) ℂ)) w=0 := by
    intro w hw
    cases w with
    | nil => simp at hw
    | cons j w => simp [matrixWord]
  obtain ⟨K,hK,D,P,h⟩ := source_certificate_filter Unit Unit Unit (Unit ⊕ Unit) 2 1
    (fun (_ : Unit) => (1 : Matrix Unit Unit ℂ)) T a0 (fun (_ : Unit) => 0) 0 p q 1 1
    T_psd hs coefficients hn (by simp [q]) (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]) (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry])
  refine ⟨K,hK,D,P,?_⟩
  intro S _ _ Z U hU hspec
  have hh := h S Z U hU hspec
  refine ⟨?_,hh.2.2.1,hh.2.2.2.1⟩
  simpa [ncPolyEval,q,ncWordEval] using hh.1
end Tests.MultivarNormSourceCertificate

#print axioms Qatlib.Papers.PolyTransform26.ResidualCert.source_certificate_response
#print axioms Qatlib.Papers.PolyTransform26.ResidualCert.certificate_successor_defect
#print axioms QuantumAlgorithmResearch.MultivarNorm.packing_amplify_block

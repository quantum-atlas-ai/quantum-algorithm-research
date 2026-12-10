import QuantumAlgorithmResearch.MultivarNorm.CompactCertificateFilter
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra.NCResponseData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.PolyTransform26.ResidualCert
open Qatlib.Concepts.BlockEncoding.Postselection

/-! Frozen types and a genuine rank-deficient certificate for a nonzero target. -/
namespace Tests.MultivarNormCompactCertificate
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Finite successor Gram data produce a contractive transfer and its complete
polynomial response, including singular coefficient matrices and empty registers. -/
example : ∀ (X Y J : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]
    (r D : ℕ) (F : J → Matrix Y X ℂ) (Q : Matrix X (Fin r) ℂ)
    (a0 : EuclideanSpace ℂ (Fin r)) (Ares : J → Matrix (Fin r) (Fin r) ℂ)
    (d : ℂ) (pRow : J → Fin r → ℂ) (q : NCPoly J),
  (∀ j w, q (j::w)=∑ t, pRow j t*residualCoeff a0 Ares w t) →
  (∀ w : List J, w.length=D → matrixWord Ares w=0) →
  ((compactSuccessorInput F Q)ᴴ*compactSuccessorInput F Q -
    (compactSuccessorOutput Q a0 Ares d pRow)ᴴ*
      compactSuccessorOutput Q a0 Ares d pRow).PosSemidef →
  ∃ V : Matrix (X ⊕ Unit) (Y ⊕ Unit) ℂ,
    ‖V‖ ≤ 1 ∧
    V*compactSuccessorInput F Q=compactSuccessorOutput Q a0 Ares d pRow ∧
    (∀ x, V (Sum.inl x) (Sum.inr ())=compactResponse Q a0 Ares [] x) ∧
    V (Sum.inr ()) (Sum.inr ())=d ∧
    (∀ j w, (V.submatrix Sum.inl Sum.inl*F j).toEuclideanLin
      (compactResponse Q a0 Ares w)=compactResponse Q a0 Ares (j::w)) ∧
    (∀ w, D ≤ w.length → compactResponse Q a0 Ares w=0) ∧
    (∀ j w, q (j::w)=∑ x, (∑ y, V (Sum.inr ()) (Sum.inl y)*F j y x)*
      compactResponse Q a0 Ares w x) := compact_certificate_response

example : ∀ (X Y J Aux : Type)
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]
    [Fintype Aux] [DecidableEq Aux]
    (r degree : ℕ) (F : J → Matrix Y X ℂ) (Q : Matrix X (Fin r) ℂ)
    (a0 : EuclideanSpace ℂ (Fin r)) (Ares : J → Matrix (Fin r) (Fin r) ℂ)
    (d : ℂ) (pRow : J → Fin r → ℂ) (q : NCPoly J)
    (Rin : Matrix Aux (X ⊕ Unit) ℂ) (Fout : Matrix Aux (Y ⊕ Unit) ℂ),
  (∀ j w, q (j::w)=∑ t, pRow j t*residualCoeff a0 Ares w t) →
  (∀ w : List J, w.length=degree → matrixWord Ares w=0) → q []=d →
  ((compactSuccessorInput F Q)ᴴ*compactSuccessorInput F Q -
    (compactSuccessorOutput Q a0 Ares d pRow)ᴴ*compactSuccessorOutput Q a0 Ares d pRow).PosSemidef →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Rin → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Fout →
  ∃ Dgate Pgate : Matrix (PackingMemoryAux Aux X ⊕ PackingMemoryAux Aux X)
      (PackingMemoryAux Aux X ⊕ PackingMemoryAux Aux X) ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
    (U : Matrix (Aux × S) (Aux × S) ℂ),
  U ∈ Matrix.unitaryGroup (Aux × S) ℂ →
  (Matrix.kronecker Fout (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker Rin (1 : Matrix S S ℂ) = packingJointBlock F A →
  let cs := packingFeedbackWord (S := S) (packingMemoryWork X Rin)
    (packingMemorySaved X Rin) (compactResponse Q a0 Ares) degree Dgate Pgate
  let E := packingExternalFrame (S := S) (packingMemoryWork X Rin)
  let V := oneQuerySignalRaw (packingMemoryRaw (Unit ⊕ X) U)
  ProjectedUnitaryEncoding (ncPolyEval A q) (evaluate V cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 2 * degree + 1 ∧
  adjointGateCount cs = 7 * degree + 2 ∧
  Fintype.card (PackingMemoryAux Aux X ⊕ PackingMemoryAux Aux X) =
    2 * (1 + Fintype.card X) * Fintype.card Aux ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
    postselectionVector (evaluate V cs) E E ψ = (ncPolyEval A q) *ᵥ ψ ∧
    postselectionProbability (evaluate V cs) E E ψ =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector ((ncPolyEval A q) *ᵥ ψ)‖ ^ 2 ∧
    postselectionOutput (evaluate V cs) E E ψ =
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState ((ncPolyEval A q) *ᵥ ψ) ∧
    (Qatlib.Foundations.PureStateMath.Normalized ψ → postselectionProbability (evaluate V cs) E E ψ ∈
      Set.Icc (0 : ℝ) 1) ∧
    ((ncPolyEval A q) *ᵥ ψ = 0 → postselectionProbability (evaluate V cs) E E ψ = 0 ∧
      postselectionOutput (evaluate V cs) E E ψ = none) := compact_certificate_filter

end Tests.MultivarNormCompactCertificate

namespace Tests.MultivarNormCompactCertificate
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable def testQ : Matrix Unit (Fin 2) ℂ := fun _ t => if t=0 then 1 else 0
noncomputable def testA0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1,0]
noncomputable def testPoly : NCPoly Unit := Finsupp.single [()] 1
noncomputable def testRow : Unit → Fin 2 → ℂ := fun _ t => if t=0 then 1 else 0
noncomputable def testInput := compactSuccessorInput (fun (_ : Unit) => (1 : Matrix Unit Unit ℂ)) testQ
noncomputable def testOutput := compactSuccessorOutput testQ testA0 (fun (_ : Unit) => 0) 0 testRow

theorem test_gram : testInputᴴ*testInput=testOutputᴴ*testOutput := by
  ext i j
  rcases i with i|⟨i,t⟩ <;> rcases j with j|⟨j,u⟩
  · norm_num [testInput,testOutput,compactSuccessorInput,compactSuccessorOutput,testQ,testA0,testRow,
      Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Fintype.sum_sum_type,Fin.sum_univ_succ]
  · fin_cases u <;> norm_num [testInput,testOutput,compactSuccessorInput,compactSuccessorOutput,testQ,testA0,testRow,
      Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Fintype.sum_sum_type,Fin.sum_univ_succ]
  · fin_cases t <;> norm_num [testInput,testOutput,compactSuccessorInput,compactSuccessorOutput,testQ,testA0,testRow,
      Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Fintype.sum_sum_type,Fin.sum_univ_succ]
  · fin_cases t <;> fin_cases u <;> norm_num [testInput,testOutput,compactSuccessorInput,compactSuccessorOutput,testQ,testA0,testRow,
      Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Fintype.sum_sum_type,Fin.sum_univ_succ]

theorem test_rank_deficient : (testInputᴴ*testInput).det=0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero (Sum.inr ((),(1 : Fin 2)))
  intro j
  rcases j with j|⟨j,u⟩ <;> simp [testInput,compactSuccessorInput,testQ,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_sum_type]

theorem test_coefficients (j : Unit) (w : List Unit) :
    testPoly (j::w)=∑ t, testRow j t*residualCoeff testA0 (fun (_ : Unit) => 0) w t := by
  cases j
  cases w with
  | nil => simp [testPoly,testRow,residualCoeff,testA0]
  | cons j w => simp [testPoly,residualCoeff]

theorem test_nilpotent (w : List Unit) (hw : w.length=1) :
    matrixWord (fun (_ : Unit) => (0 : Matrix (Fin 2) (Fin 2) ℂ)) w=0 := by
  cases w with
  | nil => simp at hw
  | cons j w => simp [matrixWord]
end Tests.MultivarNormCompactCertificate

namespace Tests.MultivarNormCompactCertificate
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator ComplexOrder
/-- A singular three-column certificate produces the actual original-query word. -/
example : ∃ D P : Matrix
    (PackingMemoryAux (Unit ⊕ Unit) Unit ⊕ PackingMemoryAux (Unit ⊕ Unit) Unit)
    (PackingMemoryAux (Unit ⊕ Unit) Unit ⊕ PackingMemoryAux (Unit ⊕ Unit) Unit) ℂ,
    ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Unit → Matrix S S ℂ)
      (U : Matrix ((Unit ⊕ Unit) × S) ((Unit ⊕ Unit) × S) ℂ),
    U ∈ Matrix.unitaryGroup ((Unit ⊕ Unit) × S) ℂ →
    (Matrix.kronecker (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) (1 : Matrix S S ℂ) =
      packingJointBlock (fun (_ : Unit) => (1 : Matrix Unit Unit ℂ)) A →
    let cs := packingFeedbackWord (S := S) (packingMemoryWork Unit (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ))
      (packingMemorySaved Unit (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ))
      (compactResponse testQ testA0 (fun (_ : Unit) => 0)) 1 D P
    let E := packingExternalFrame (S := S) (packingMemoryWork Unit (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ))
    ProjectedUnitaryEncoding (A ()) (evaluate (oneQuerySignalRaw (packingMemoryRaw (Unit ⊕ Unit) U)) cs) E E ∧
      adjointQueryCount cs=3 ∧ adjointGateCount cs=9 := by
  have hg : (testInputᴴ*testInput-testOutputᴴ*testOutput).PosSemidef := by
    rw [test_gram,sub_self]
    exact Matrix.PosSemidef.zero
  obtain ⟨D,P,h⟩ := compact_certificate_filter Unit Unit Unit (Unit ⊕ Unit) 2 1
    (fun (_ : Unit) => (1 : Matrix Unit Unit ℂ)) testQ testA0 (fun (_ : Unit) => 0)
    0 testRow testPoly 1 1 test_coefficients test_nilpotent
    (by simp [testPoly]) hg (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]) (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry])
  refine ⟨D,P,?_⟩
  intro S _ _ A U hU hspec
  have hr := h S A U hU hspec
  refine ⟨?_,hr.2.2.1,hr.2.2.2.1⟩
  simpa [ncPolyEval,testPoly,ncWordEval] using hr.1
end Tests.MultivarNormCompactCertificate

#print axioms Qatlib.Papers.PolyTransform26.ResidualCert.compact_certificate_response
#print axioms QuantumAlgorithmResearch.MultivarNorm.compact_certificate_filter
#print axioms Qatlib.Concepts.MpsAdaptation.MpsTransfer.gram_full_rank_transfer

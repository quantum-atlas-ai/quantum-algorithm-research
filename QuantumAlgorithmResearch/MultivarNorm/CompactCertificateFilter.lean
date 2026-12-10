module

public import Qatlib.Papers.PolyTransform26.ResidualCert.TransferExtraction
public import QuantumAlgorithmResearch.MultivarNorm.JointMemoryFilter
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.BlockEncoding.Postselection
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
public import Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra.NCResponseData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.PolyTransform26.ResidualCert
open Qatlib.Concepts.BlockEncoding.Postselection

/-! # The original-query filter from a finite compact Gram certificate

The certificate produces the transfer, complete response, and original-query word.
This removes a supplied-realization premise, but does not construct the residual
coordinates or Gram certificate, or assert finite-bit classical resource bounds.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem compact_certificate_filter : ∀ (X Y J Aux : Type)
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
      postselectionOutput (evaluate V cs) E E ψ = none) := by
  intro X Y J Aux _ _ _ _ _ _ _ _ r degree F Q a0 Ares d pRow q Rin Fout hcoef hn hqnil hgram hR hF
  obtain ⟨V,hV,_,hinj,hd,hrec,htr,hcoef'⟩ :=
    compact_certificate_response X Y J r degree F Q a0 Ares d pRow q hcoef hn hgram
  let a := V.submatrix Sum.inl Sum.inl
  let c : Y → ℂ := fun y => V (Sum.inr ()) (Sum.inl y)
  have hp : packingTransfer a (compactResponse Q a0 Ares []) c d=V := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · cases j
      exact (hinj i).symm
    · cases i
      rfl
    · cases i; cases j
      exact hd.symm
  exact packing_memory_polynomial_filter X Y J Aux a c d F (compactResponse Q a0 Ares)
    q degree Rin Fout hrec htr hqnil hcoef' hR hF (hp ▸ hV)

end QuantumAlgorithmResearch.MultivarNorm

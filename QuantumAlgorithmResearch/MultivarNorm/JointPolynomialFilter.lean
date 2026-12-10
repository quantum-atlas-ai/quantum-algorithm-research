module

public import QuantumAlgorithmResearch.MultivarNorm.JointPolynomialCircuit
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.BlockEncoding.Postselection
public import Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointWord
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
public import Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra.NCResponseData

@[expose] public section

open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability

/-! # The actual heralded output of the certificate-conditioned original-query word -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- G33: construct the word and decode its actual successful and kernel branches. -/
theorem packing_polynomial_filter : ∀ (X Y J Aux : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype J] [Fintype Aux] [DecidableEq Aux]
    (a : Matrix X Y ℂ) (c : Y → ℂ) (d : ℂ) (F : J → Matrix Y X ℂ)
    (H : List J → EuclideanSpace ℂ X) (q : NCPoly J) (degree : ℕ)
    (Jnum Rin : Matrix Aux (X ⊕ Unit) ℂ) (Fout : Matrix Aux (Y ⊕ Unit) ℂ)
    (Sc Sin Sout : Matrix Aux X ℂ),
  (∀ j w, (packingTransition a F j).toEuclideanLin (H w) = H (j :: w)) →
  (∀ w, degree ≤ w.length → H w = 0) →
  q [] = d → (∀ j w, q (j :: w) = ∑ x, packingCollection c F j x * H w x) →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jnum → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Rin → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Fout →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sc → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sin → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sout →
  Jnumᴴ * Sc = 0 → Rinᴴ * Sin = 0 → Foutᴴ * Sout = 0 →
  ‖packingTransfer a (H []) c d‖ ≤ 1 →
  ∃ Dgate Pgate : Matrix (Aux ⊕ Aux) (Aux ⊕ Aux) ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
    (U : Matrix (Aux × S) (Aux × S) ℂ),
  U ∈ Matrix.unitaryGroup (Aux × S) ℂ →
  (Matrix.kronecker Fout (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker Rin (1 : Matrix S S ℂ) = packingJointBlock F A →
  (Matrix.kronecker Sout (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker Sin (1 : Matrix S S ℂ) = 1 →
  let cs := packingFeedbackWord (S := S) Jnum Sc H degree Dgate Pgate
  let E := packingExternalFrame (S := S) Jnum
  ProjectedUnitaryEncoding (ncPolyEval A q) (evaluate (oneQuerySignalRaw U) cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 2 * degree + 1 ∧
  adjointGateCount cs = 7 * degree + 2 ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
    postselectionVector (evaluate (oneQuerySignalRaw U) cs) E E ψ = (ncPolyEval A q) *ᵥ ψ ∧
    postselectionProbability (evaluate (oneQuerySignalRaw U) cs) E E ψ =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector ((ncPolyEval A q) *ᵥ ψ)‖ ^ 2 ∧
    postselectionOutput (evaluate (oneQuerySignalRaw U) cs) E E ψ =
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState ((ncPolyEval A q) *ᵥ ψ) ∧
    (Qatlib.Foundations.PureStateMath.Normalized ψ →
      postselectionProbability (evaluate (oneQuerySignalRaw U) cs) E E ψ ∈ Set.Icc (0 : ℝ) 1) ∧
    ((ncPolyEval A q) *ᵥ ψ = 0 →
      postselectionProbability (evaluate (oneQuerySignalRaw U) cs) E E ψ = 0 ∧
      postselectionOutput (evaluate (oneQuerySignalRaw U) cs) E E ψ = none)
 := by
  intro X Y J Aux _ _ _ _ _ _ _ a c d F H q degree Jnum Rin Fout Sc Sin Sout
    hrec htruncate hqnil hq hJ hRin hFout hSc hSin hSout hJSc hRinSin hFoutSout hV
  obtain ⟨Dgate, Pgate, h⟩ := packing_polynomial_circuit X Y J Aux a c d F H q degree
    Jnum Rin Fout Sc Sin Sout hrec htruncate hqnil hq hJ hRin hFout hSc hSin hSout
    hJSc hRinSin hFoutSout hV
  refine ⟨Dgate, Pgate, ?_⟩
  intro S _ _ A U hU hspec hid
  obtain ⟨he, hw, hqcs, hgcs⟩ := h S A U hU hspec hid
  refine ⟨he, hw, hqcs, hgcs, ?_⟩
  intro ψ
  obtain ⟨hv, hp, ho⟩ := polynomial_word_postselection (oneQuerySignalRaw U)
    (packingFeedbackWord Jnum Sc H degree Dgate Pgate) (packingExternalFrame Jnum) A q ψ he
  refine ⟨hv, hp, ho, ?_, ?_⟩
  · intro hψ
    exact polynomial_word_probability (oneQuerySignalRaw U)
      (packingFeedbackWord Jnum Sc H degree Dgate Pgate) (packingExternalFrame Jnum)
      A q ψ he hψ
  · intro hker
    exact polynomial_word_kernel (oneQuerySignalRaw U)
      (packingFeedbackWord Jnum Sc H degree Dgate Pgate) (packingExternalFrame Jnum)
      A q ψ he hker

end QuantumAlgorithmResearch.MultivarNorm

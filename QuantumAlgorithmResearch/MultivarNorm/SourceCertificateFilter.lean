module

public import QuantumAlgorithmResearch.MultivarNorm.CompactCertificateFilter
public import QuantumAlgorithmResearch.MultivarNorm.JointAmplification
public import Qatlib.Papers.PolyTransform26.ResidualCert.CertificateGram
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.BlockEncoding.Postselection
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
public import Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra.NCResponseData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.GramQueryCore.GramRealization
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.PolyTransform26.ResidualCert
open Qatlib.Concepts.BlockEncoding.Postselection

/-! # Original finite certificate to a complete same-oracle filter

T and its computed finite defect are the certificate inputs. The response map,
transfer, amplified frames, actual original U/U† word, and Born branch are produced.
Residual/certificate production and finite-bit synthesis costs remain separate.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxSize 512 in
theorem source_certificate_filter : ∀ (A B J Aux : Type)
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
      postselectionOutput (evaluate V cs) E E ψ=none) := by
  intro A B J Aux _ _ _ _ _ _ _ _ r degree F T a0 Ares d p q Rin Fout hT hS hq hn hnil hR hF
  obtain ⟨K,hK⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.gram_positive_matrix_actual_factorization (B × Fin r) T hT
  have hgram : (compactSuccessorInput (fun j => F j ⊗ₖ (1 : Matrix (B × Fin r) (B × Fin r) ℂ)) (certificateStackedFactor K))ᴴ *
      compactSuccessorInput (fun j => F j ⊗ₖ (1 : Matrix (B × Fin r) (B × Fin r) ℂ)) (certificateStackedFactor K) -
      (compactSuccessorOutput (certificateStackedFactor K) a0 Ares d p)ᴴ * compactSuccessorOutput (certificateStackedFactor K) a0 Ares d p
      |>.PosSemidef := by
    rw [certificate_successor_defect F T a0 Ares d p K hK]
    exact hS
  obtain ⟨Dgate,Pgate,h⟩ := compact_certificate_filter (B × (B × Fin r)) (A × (B × Fin r)) J
    ((Unit ⊕ (B × Fin r)) × Aux) r degree
    (fun j => F j ⊗ₖ (1 : Matrix (B × Fin r) (B × Fin r) ℂ)) (certificateStackedFactor K)
    a0 Ares d p q (packingAmplifyFrame Rin) (packingAmplifyFrame Fout) hq hn hnil hgram
    (packing_amplify_isometry Rin hR) (packing_amplify_isometry Fout hF)
  refine ⟨K,hK,Dgate,Pgate,?_⟩
  intro S _ _ Z U hU hspec
  have hh := h S Z (packingMemoryRaw (Unit ⊕ (B × Fin r)) U) (packing_memory_raw_unitary hU)
    (packing_amplify_block Rin Fout F Z U hspec)
  refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_,hh.2.2.2.2.2⟩
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin,PackingMemoryAux]
  ring
end QuantumAlgorithmResearch.MultivarNorm

module

public import QuantumAlgorithmResearch.MultivarNorm.JointMemory
public import QuantumAlgorithmResearch.MultivarNorm.JointPolynomialFilter
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.BlockEncoding.Postselection
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
public import Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra.NCResponseData

@[expose] public section

open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding.Postselection

/-! # The polynomial filter in the original single-block access model

Only the original selected input/output frames are inputs. The saved banks
are constructed in finite memory; numerical gates precede every signal/oracle.
The resource ledger counts original queries and fixed matrix macros, not a
finite-bit gate synthesis or a procedure generating the given realization.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- G35: an actual counted filter, with no separate saved-bank access promise. -/
theorem packing_memory_polynomial_filter : ∀ (X Y J Aux : Type)
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J]
    [Fintype Aux] [DecidableEq Aux]
    (a : Matrix X Y ℂ) (c : Y → ℂ) (d : ℂ) (F : J → Matrix Y X ℂ)
    (H : List J → EuclideanSpace ℂ X) (q : NCPoly J) (degree : ℕ)
    (Rin : Matrix Aux (X ⊕ Unit) ℂ) (Fout : Matrix Aux (Y ⊕ Unit) ℂ),
  (∀ j w, (packingTransition a F j).toEuclideanLin (H w) = H (j :: w)) →
  (∀ w, degree ≤ w.length → H w = 0) →
  q [] = d → (∀ j w, q (j :: w) = ∑ x, packingCollection c F j x * H w x) →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Rin → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Fout → ‖packingTransfer a (H []) c d‖ ≤ 1 →
  ∃ Dgate Pgate : Matrix (PackingMemoryAux Aux X ⊕ PackingMemoryAux Aux X)
      (PackingMemoryAux Aux X ⊕ PackingMemoryAux Aux X) ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
    (U : Matrix (Aux × S) (Aux × S) ℂ),
  U ∈ Matrix.unitaryGroup (Aux × S) ℂ →
  (Matrix.kronecker Fout (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker Rin (1 : Matrix S S ℂ) = packingJointBlock F A →
  let cs := packingFeedbackWord (S := S) (packingMemoryWork X Rin)
    (packingMemorySaved X Rin) H degree Dgate Pgate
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
  intro X Y J Aux _ _ _ _ _ _ _ a c d F H q degree Rin Fout hrec htr hnil hcoef hR hF hV
  obtain ⟨hRi,hFo,hSi,hSo,hRS,hFS,_,hbanks⟩ := packing_memory_banks X Y J Aux Rin Fout F hR hF
  obtain ⟨Dgate,Pgate,h⟩ := packing_polynomial_filter X Y J (PackingMemoryAux Aux X)
    a c d F H q degree (packingMemoryWork X Rin) (packingMemoryWork X Rin)
    (packingMemoryWork X Fout) (packingMemorySaved X Rin) (packingMemorySaved X Rin)
    (packingMemorySaved X Fout) hrec htr hnil hcoef hRi hRi hFo hSi hSi hSo hRS hRS hFS hV
  refine ⟨Dgate,Pgate,?_⟩
  intro S _ _ A U hU hspec
  obtain ⟨hVU,hwork,hsaved,_,_⟩ := hbanks S A U hU hspec
  obtain ⟨he,hw,hq,hg,hborn⟩ := h S A (packingMemoryRaw (Unit ⊕ X) U) hVU hwork hsaved
  refine ⟨he,hw,hq,hg,?_,hborn⟩
  rw [Fintype.card_sum, packing_memory_dimension, ← two_mul, Nat.mul_assoc]

end QuantumAlgorithmResearch.MultivarNorm

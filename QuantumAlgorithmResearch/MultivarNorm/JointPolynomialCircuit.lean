module

public import QuantumAlgorithmResearch.MultivarNorm.JointPackingFrames
public import QuantumAlgorithmResearch.MultivarNorm.JointCircuitData
public import QuantumAlgorithmResearch.MultivarNorm.PolynomialFeedbackWord
public import QuantumAlgorithmResearch.MultivarNorm.PolynomialPostselection
public import Lean.Elab.Tactic.Omega

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.QspSimulation.Achievability

/-! # Certificate-conditioned original-query polynomial circuit

The primitive access predicate determines the one-query macro's four corners.
The numerical choices precede all signal sizes, matrix tuples and completions.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

/-- Consume fixed numerical gates satisfying the full one-query macro specification.
The polynomial feedback proof does not choose or replace the supplied gates. -/
theorem packing_polynomial_circuit_of_macro : ∀ (X Y J Aux : Type) [Fintype X] [DecidableEq X]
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
  ∀ Dgate Pgate : Matrix (Aux ⊕ Aux) (Aux ⊕ Aux) ℂ,
  (∀ (S : Type) [Fintype S] [DecidableEq S] (U : Matrix (Aux × S) (Aux × S) ℂ),
    U ∈ Matrix.unitaryGroup (Aux × S) ℂ →
    (Sout ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U * (Sin ⊗ₖ (1 : Matrix S S ℂ)) = 1 →
    WellFormedAdjointCircuit (oneQuerySignalWord (S := S) Dgate Pgate) ∧
    adjointQueryCount (oneQuerySignalWord (S := S) Dgate Pgate) = 1 ∧
    adjointGateCount (oneQuerySignalWord (S := S) Dgate Pgate) = 2 ∧
    ProjectedUnitaryEncoding
      ((packingTransfer a (H []) c d * Foutᴴ) ⊗ₖ (1 : Matrix S S ℂ) * U *
        (Rin ⊗ₖ (1 : Matrix S S ℂ)))
      (evaluate (oneQuerySignalRaw U) (oneQuerySignalWord Dgate Pgate))
      (oneQuerySignalFrame Jnum) (oneQuerySignalFrame Jnum) ∧
    evaluate (oneQuerySignalRaw U) (oneQuerySignalWord Dgate Pgate) *
      oneQuerySignalFrame Sc = oneQuerySignalFrame Sc) →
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
  adjointGateCount cs = 7 * degree + 2
 := by
  intro X Y J Aux _ _ _ _ _ _ _ a c d F H q degree Jnum Rin Fout Sc Sin Sout
    hrec htruncate hqnil hq hJ _hRin _hFout hSc _hSin _hSout hJSc _hRinSin _hFoutSout
    Dgate Pgate hm
  let K := packingTransfer a (H []) c d
  intro S _ _ A U hU hspec hid
  let W := evaluate (oneQuerySignalRaw U) (oneQuerySignalWord (S := S) Dgate Pgate)
  let Z := oneQuerySignalFrame (S := S) Jnum
  let Jst := oneQueryClean (packingStateFrame Jnum)
  let Jsave := oneQueryClean Sc
  let E := packingExternalFrame (S := S) Jnum
  obtain ⟨hw, hqueries, hgates, he, hfixed⟩ := hm S U hU hid
  have hJst : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jst := one_query_clean_isometry _ (packing_state_isometry Jnum hJ)
  have hJsave : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jsave := one_query_clean_isometry Sc hSc
  have hcross : Jstᴴ * Jsave = 0 := packing_state_saved_orthogonal Jnum Sc hJSc
  obtain ⟨hE, horth⟩ := packing_external_geometry (S := S) Jnum hJ
  have hfactor : Matrix.kronecker (K * Foutᴴ) (1 : Matrix S S ℂ) =
      Matrix.kronecker K (1 : Matrix S S ℂ) *
        (Matrix.kronecker Fout (1 : Matrix S S ℂ))ᴴ := by
    change (K * Foutᴴ) ⊗ₖ (1 : Matrix S S ℂ) =
      (K ⊗ₖ (1 : Matrix S S ℂ)) * (Fout ⊗ₖ (1 : Matrix S S ℂ))ᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hwhole : compress Z W Z = packingSelected a (H []) c d F A := by
    rw [he.encoded]
    simp only [Matrix.kronecker] at hfactor ⊢
    rw [hfactor]
    simpa only [packingSelected, K, Matrix.kronecker, Matrix.mul_assoc] using
      congrArg (fun M => Matrix.kronecker K (1 : Matrix S S ℂ) * M) hspec
  have hT : (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W *
      Matrix.kronecker Jst (1 : Matrix S S ℂ) = ncTransition (packingTransition a F) A := by
    change compress (oneQuerySignalFrame (S := S) (packingStateFrame Jnum)) W
      (oneQuerySignalFrame (S := S) (packingStateFrame Jnum)) = _
    rw [packing_state_signal]
    rw [packing_subframe_compress, hwhole]
    exact packing_state_corner a (H []) c d F A
  have hB : (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W * E = ncInjection H := by
    change compress (oneQuerySignalFrame (S := S) (packingStateFrame Jnum)) W
      (packingExternalFrame (S := S) Jnum) = _
    rw [packing_state_signal]
    unfold packingExternalFrame
    rw [packing_subframe_compress, hwhole]
    exact packing_injection_corner a (H []) c d F A
  have hC : Eᴴ * W * Matrix.kronecker Jst (1 : Matrix S S ℂ) =
      ncCollection (packingCollection c F) A := by
    change compress (packingExternalFrame (S := S) Jnum) W
      (oneQuerySignalFrame (S := S) (packingStateFrame Jnum)) = _
    rw [packing_state_signal]
    unfold packingExternalFrame
    rw [packing_subframe_compress, hwhole]
    exact packing_collection_corner a (H []) c d F A
  have hd : compress E W E = d • (1 : Matrix S S ℂ) := by
    unfold E packingExternalFrame
    rw [packing_subframe_compress, hwhole]
    exact packing_constant_corner a (H []) c d F A
  have hfix : W * Matrix.kronecker Jsave (1 : Matrix S S ℂ) =
      Matrix.kronecker Jsave (1 : Matrix S S ℂ) := hfixed
  have hp := polynomial_feedback_expanded X J (Aux ⊕ Aux) (packingTransition a F) H
    (packingCollection c F) d q degree Jst Jsave hrec htruncate hqnil hq hJst hJsave hcross
    S A (oneQuerySignalRaw U) (oneQuerySignalWord Dgate Pgate) E
    (oneQuerySignalRaw_unitary hU) hw hqueries hE horth hfix hT hB hC hd
  have hp' : ProjectedUnitaryEncoding (ncPolyEval A q)
      (evaluate (oneQuerySignalRaw U) (packingFeedbackWord Jnum Sc H degree Dgate Pgate)) E E ∧
      WellFormedAdjointCircuit (packingFeedbackWord (S := S) Jnum Sc H degree Dgate Pgate) ∧
      adjointQueryCount (packingFeedbackWord (S := S) Jnum Sc H degree Dgate Pgate) =
        2 * degree + 1 ∧
      adjointGateCount (packingFeedbackWord (S := S) Jnum Sc H degree Dgate Pgate) =
        3 * degree + (2 * degree + 1) *
          adjointGateCount (oneQuerySignalWord (S := S) Dgate Pgate) := by
    simpa only [packingFeedbackWord, Jst, Jsave] using hp
  refine ⟨hp'.1, hp'.2.1, hp'.2.2.1, ?_⟩
  rw [hp'.2.2.2, hgates]
  omega

/-- G32: emit a true original-query word from the primitive raw specified block. -/
theorem packing_polynomial_circuit : ∀ (X Y J Aux : Type) [Fintype X] [DecidableEq X]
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
  adjointGateCount cs = 7 * degree + 2 := by
  intro X Y J Aux _ _ _ _ _ _ _ a c d F H q degree Jnum Rin Fout Sc Sin Sout
    hrec htr hnil hcoef hJ hR hF hSc hSi hSo hJS hRS hFS hK
  obtain ⟨P,D,hm⟩ := one_query_signal_macro_identity Jnum Rin Fout Sc Sin Sout
    (packingTransfer a (H []) c d) hJ hR hF hSc hSi hSo hJS hRS hFS hK
  exact ⟨D,P,packing_polynomial_circuit_of_macro X Y J Aux a c d F H q degree
    Jnum Rin Fout Sc Sin Sout hrec htr hnil hcoef hJ hR hF hSc hSi hSo hJS hRS hFS D P hm⟩

end QuantumAlgorithmResearch.MultivarNorm

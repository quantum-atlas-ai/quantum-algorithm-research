import QuantumAlgorithmResearch.MultivarNorm.JointPolynomialFilter
import Qatlib.Concepts.OperatorErrors.Robustness
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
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
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection

/-! Full frozen types and actual nonvacuous boundary executions for G31–G33. -/
namespace Tests.MultivarNormPacking
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator Kronecker

-- Complete frozen G31; all source and cost quantifiers are retained.
example : ∀ (X Y J : Type) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype J]
    (a : Matrix X Y ℂ) (b : EuclideanSpace ℂ X) (c : Y → ℂ) (d : ℂ)
    (F : J → Matrix Y X ℂ),
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ),
  let M := Matrix.kronecker (packingTransfer a b c d) (1 : Matrix S S ℂ) *
    packingJointBlock F A
  M.submatrix packingStateIndex packingStateIndex =
      ncTransition (packingTransition a F) A ∧
  M.submatrix packingStateIndex packingExternalIndex = ncResponseTensor b 1 ∧
  M.submatrix packingExternalIndex packingStateIndex = ncCollection (packingCollection c F) A ∧
  M.submatrix packingExternalIndex packingExternalIndex = d • (1 : Matrix S S ℂ)
 := by
  intro X Y J _ _ _ _ _ a b c d F S _ _ A
  exact packing_four_corners a b c d F A

-- Complete frozen G32; all source and cost quantifiers are retained.
example : ∀ (X Y J Aux : Type) [Fintype X] [DecidableEq X]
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
  adjointGateCount cs = 7 * degree + 2
 := packing_polynomial_circuit

-- Complete frozen G33; all source and cost quantifiers are retained.
example : ∀ (X Y J Aux : Type) [Fintype X] [DecidableEq X]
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
 := packing_polynomial_filter

#print axioms QuantumAlgorithmResearch.MultivarNorm.packing_four_corners
#print axioms QuantumAlgorithmResearch.MultivarNorm.packing_polynomial_circuit
#print axioms QuantumAlgorithmResearch.MultivarNorm.packing_polynomial_filter


-- Every feedback gate of this construction is numerical tensor signal identity;
-- the column flattening does not introduce signal-dependent known rotations.
example {Aux X J S : Type} [Fintype Aux] [DecidableEq Aux]
    [Fintype X] [DecidableEq X] [Fintype J] [Fintype S] [DecidableEq S]
    (Jnum : Matrix Aux (X ⊕ Unit) ℂ) (Sc : Matrix Aux X ℂ)
    (H : List J → EuclideanSpace ℂ X) (s : ℕ) :
    feedbackFrameSwap
      (responseFeedbackPort S (oneQueryClean (packingStateFrame Jnum)) (oneQueryClean Sc) H s).active
      (responseFeedbackPort S (oneQueryClean (packingStateFrame Jnum)) (oneQueryClean Sc) H s).saved =
    Matrix.kronecker (feedbackFrameSwap
      (oneQueryClean (packingStateFrame Jnum) * responseGradeFrame H s)
      (oneQueryClean Sc * responseGradeFrame H s)) (1 : Matrix S S ℂ) :=
  response_feedback_port_swap _ _ H s

private def constantFrame : Matrix Unit (Fin 0 ⊕ Unit) ℂ := fun _ _ => 1
private def noBank : Matrix Unit (Fin 0) ℂ := 0
private noncomputable def constantPoly (d : ℂ) : NCPoly Bool := Finsupp.single [] d

private theorem constantFrame_isometry : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry constantFrame := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext i j
  cases i with
  | inl i => exact Fin.elim0 i
  | inr i =>
    cases j with
    | inl j => exact Fin.elim0 j
    | inr j =>
      cases i
      cases j
      simp [constantFrame, Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem noBank_isometry : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry noBank := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext i
  exact Fin.elim0 i

private theorem constant_transfer_bound (d : ℂ) (hd : ‖d‖ ≤ 1) :
    ‖packingTransfer (0 : Matrix (Fin 0) (Fin 0) ℂ) (0 : EuclideanSpace ℂ (Fin 0))
      (fun _ : Fin 0 => (0 : ℂ)) d‖ ≤ 1 := by
  have he : packingTransfer (0 : Matrix (Fin 0) (Fin 0) ℂ) (0 : EuclideanSpace ℂ (Fin 0))
      (fun _ : Fin 0 => (0 : ℂ)) d = d • (1 : Matrix (Fin 0 ⊕ Unit) (Fin 0 ⊕ Unit) ℂ) := by
    ext i j
    cases i with
    | inl i => exact Fin.elim0 i
    | inr i =>
      cases j with
      | inl j => exact Fin.elim0 j
      | inr j =>
        cases i
        cases j
        simp [packingTransfer]
  rw [he, norm_smul]
  have hi : ‖(1 : Matrix (Fin 0 ⊕ Unit) (Fin 0 ⊕ Unit) ℂ)‖ ≤ 1 :=
    unitary_norm_le_one (by simp)
  exact (mul_le_mul_of_nonneg_left hi (norm_nonneg d)).trans (by simpa using hd)

-- One actual raw identity query, including arbitrary signal size, with no state/bank columns.
private theorem constant_execution (d : ℂ) (hd : ‖d‖ ≤ 1) :
    ∃ Dgate Pgate : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ,
    ∀ (S : Type) [Fintype S] [DecidableEq S],
      let U : Matrix (Unit × S) (Unit × S) ℂ := 1
      let cs := packingFeedbackWord (S := S) constantFrame noBank
        (fun _ : List Bool => (0 : EuclideanSpace ℂ (Fin 0))) 0 Dgate Pgate
      let E := packingExternalFrame (S := S) constantFrame
      adjointQueryCount cs = 1 ∧ adjointGateCount cs = 2 ∧
      ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
        postselectionVector (evaluate (oneQuerySignalRaw U) cs) E E ψ = d • ψ ∧
        postselectionProbability (evaluate (oneQuerySignalRaw U) cs) E E ψ =
          ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (d • ψ)‖ ^ 2 ∧
        postselectionOutput (evaluate (oneQuerySignalRaw U) cs) E E ψ =
          Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState (d • ψ) := by
  let F : Bool → Matrix (Fin 0) (Fin 0) ℂ := fun _ => 0
  let H : List Bool → EuclideanSpace ℂ (Fin 0) := fun _ => 0
  have hrec : ∀ j w, (packingTransition (0 : Matrix (Fin 0) (Fin 0) ℂ) F j).toEuclideanLin
      (H w) = H (j :: w) := by intro j w; simp [H]
  have htr : ∀ w, 0 ≤ w.length → H w = 0 := by intro w _; rfl
  have hnil : constantPoly d [] = d := by simp [constantPoly]
  have hcoef : ∀ j w, constantPoly d (j :: w) =
      ∑ x : Fin 0, packingCollection (fun _ : Fin 0 => (0 : ℂ)) F j x * H w x := by
    intro j w
    simp [constantPoly]
  have hcross : constantFrameᴴ * noBank = 0 := by simp [noBank]
  obtain ⟨Dgate, Pgate, h⟩ := packing_polynomial_filter (Fin 0) (Fin 0) Bool Unit
    0 (fun _ : Fin 0 => (0 : ℂ)) d F H (constantPoly d) 0 constantFrame constantFrame
    constantFrame noBank noBank noBank hrec htr hnil hcoef constantFrame_isometry
    constantFrame_isometry constantFrame_isometry noBank_isometry noBank_isometry
    noBank_isometry hcross hcross hcross (constant_transfer_bound d hd)
  refine ⟨Dgate, Pgate, ?_⟩
  intro S _ _
  let A : Bool → Matrix S S ℂ := fun _ => 0
  have hspec : (constantFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ *
      (1 : Matrix (Unit × S) (Unit × S) ℂ) * (constantFrame ⊗ₖ (1 : Matrix S S ℂ)) =
      packingJointBlock F A := by
    rw [Matrix.mul_one, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, show constantFrameᴴ * constantFrame = 1 from constantFrame_isometry,
      Matrix.one_mul, Matrix.one_kronecker_one]
    ext ⟨i,s⟩ ⟨j,t⟩
    cases i with
    | inl i => exact Fin.elim0 i
    | inr i =>
      cases j with
      | inl j => exact Fin.elim0 j
      | inr j =>
        cases i
        cases j
        simp [packingJointBlock, Matrix.one_apply]
  have hid : (noBank ⊗ₖ (1 : Matrix S S ℂ))ᴴ * (1 : Matrix (Unit × S) (Unit × S) ℂ) *
      (noBank ⊗ₖ (1 : Matrix S S ℂ)) = 1 := by
    ext ⟨i,s⟩ _
    exact Fin.elim0 i
  obtain ⟨_, _, hqcs, hgcs, hb⟩ := h S A 1 (by simp) hspec hid
  refine ⟨by simpa using hqcs, by simpa using hgcs, ?_⟩
  intro ψ
  have heval : ncPolyEval A (constantPoly d) = d • (1 : Matrix S S ℂ) := by
    simp [constantPoly, ncPolyEval, ncWordEval]
  obtain ⟨hv, hp, ho, _, _⟩ := hb ψ
  have hpieces := And.intro hv (And.intro hp ho)
  simpa only [H, heval, Matrix.smul_mulVec, Matrix.one_mulVec] using hpieces

-- Nonempty physical inputs have probability one in the d=1 actual constructed execution.
example : ∃ Dgate Pgate : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ,
    ∀ (S : Type) [Fintype S] [DecidableEq S] (ψ : Qatlib.Foundations.PureStateMath.QState S),
      Qatlib.Foundations.PureStateMath.Normalized ψ →
      let cs := packingFeedbackWord (S := S) constantFrame noBank
        (fun _ : List Bool => (0 : EuclideanSpace ℂ (Fin 0))) 0 Dgate Pgate
      postselectionProbability (evaluate (oneQuerySignalRaw (1 : Matrix (Unit × S) (Unit × S) ℂ)) cs)
        (packingExternalFrame (S := S) constantFrame) (packingExternalFrame (S := S) constantFrame) ψ = 1 := by
  obtain ⟨Dgate,Pgate,h⟩ := constant_execution 1 (by simp)
  refine ⟨Dgate,Pgate,?_⟩
  intro S _ _ ψ hψ
  dsimp only
  have hp := (h S).2.2 ψ
  rw [hp.2.1, one_smul, (Qatlib.Concepts.BlockEncoding.Postselection.normalized_iff_stateVector_norm ψ).mp hψ]
  norm_num

-- d=0 returns zero actual mass and none on every input, rather than a fictitious success.
example : ∃ Dgate Pgate : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ,
    ∀ (S : Type) [Fintype S] [DecidableEq S] (ψ : Qatlib.Foundations.PureStateMath.QState S),
      let cs := packingFeedbackWord (S := S) constantFrame noBank
        (fun _ : List Bool => (0 : EuclideanSpace ℂ (Fin 0))) 0 Dgate Pgate
      postselectionProbability (evaluate (oneQuerySignalRaw (1 : Matrix (Unit × S) (Unit × S) ℂ)) cs)
        (packingExternalFrame (S := S) constantFrame) (packingExternalFrame (S := S) constantFrame) ψ = 0 ∧
      postselectionOutput (evaluate (oneQuerySignalRaw (1 : Matrix (Unit × S) (Unit × S) ℂ)) cs)
        (packingExternalFrame (S := S) constantFrame) (packingExternalFrame (S := S) constantFrame) ψ = none := by
  obtain ⟨Dgate,Pgate,h⟩ := constant_execution 0 (by simp)
  refine ⟨Dgate,Pgate,?_⟩
  intro S _ _ ψ
  dsimp only
  have hp := (h S).2.2 ψ
  constructor
  · rw [hp.2.1, zero_smul]
    simp [Qatlib.Concepts.BlockEncoding.Postselection.stateVector]
  · rw [hp.2.2, zero_smul]
    simp [Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState, Qatlib.Foundations.PureStateMath.MeasureProb, Qatlib.Foundations.PureStateMath.BornProb]

end Tests.MultivarNormPacking

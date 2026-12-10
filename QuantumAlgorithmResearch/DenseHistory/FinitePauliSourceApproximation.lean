import QuantumAlgorithmResearch.DenseHistory.FinitePauliSourceWord
import QuantumAlgorithmResearch.DenseHistory.TaylorActualLCU
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.Execution.WorkspaceCP

/-!
Whole-space approximation of the actual cached Pauli source word. The
central SELECT is the same actual finite ordinarySelect on both sides;
only the actual automatic PREPARE is compared to the public placed
TaylorReferenceLCU.referenceMatrix with K=a=0 and the original n data wires.

Unitarity follows from the actual finite word legalities. Dirty SELECT
Hermiticity, positive table mass, a successful-source law, and any particular
corner frame are not inputs. The generic compression corollary concerns any
supplied true isometry; it does not identify that frame with the source's
intended clean corner. That concrete identification is a separate consumer.

The reference matrix is a semantic proof object, not a finite circuit
constructor or a free preparation operation. The instruction alphabet still
contains parameterized rational rotations.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliSourceApproximation

open Matrix TaylorFiniteInstructions
open scoped Classical Matrix.Norms.L2Operator

abbrev SourceSpace {n : ℕ} (p : PauliDyadicWeights.Packet n) :=
  Reg (FinitePauliSourceWord.wireCount (FinitePauliSourceWord.labelWidth p) n)

noncomputable def prepareMatrix {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ) :
    Matrix (SourceSpace p) (SourceSpace p) ℂ :=
  reflectionProgramMatrix ((FinitePauliSourceWord.prepare p kH).map interpret)

/-- Exactly the public referenceMatrix of the actual weights and placement. -/
noncomputable def referencePrepare {n : ℕ} (p : PauliDyadicWeights.Packet n) :
    Matrix (SourceSpace p) (SourceSpace p) ℂ :=
  TaylorReferenceLCU.referenceMatrix (PauliDyadicWeights.weights p) 0 0 n

noncomputable def selectMatrix {n : ℕ} (p : PauliDyadicWeights.Packet n) :
    Matrix (SourceSpace p) (SourceSpace p) ℂ :=
  reflectionProgramMatrix ((FinitePauliSourceWord.ordinarySelect p).map interpret)

noncomputable def actualMatrix {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ) :
    Matrix (SourceSpace p) (SourceSpace p) ℂ :=
  reflectionProgramMatrix ((FinitePauliSourceWord.ordinary p kH).map interpret)

noncomputable def referenceSandwich {n : ℕ} (p : PauliDyadicWeights.Packet n) :
    Matrix (SourceSpace p) (SourceSpace p) ℂ :=
  (referencePrepare p)ᴴ*selectMatrix p*referencePrepare p

/-- The actual P is the existing automatic placed PREPARE, not a new model. -/
theorem prepareMatrix_eq_existing {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ) :
    prepareMatrix p kH=TaylorActualLCU.preparationMatrix (PauliDyadicWeights.weights p) kH 0 0 n := rfl

theorem prepareMatrix_unitary {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ) :
    prepareMatrix p kH ∈ Matrix.unitaryGroup (SourceSpace p) ℂ :=
  reflectionProgramMatrix_unitary _ (FinitePauliSourceWord.prepare_legal p kH)

theorem referencePrepare_unitary {n : ℕ} (p : PauliDyadicWeights.Packet n) :
    referencePrepare p ∈ Matrix.unitaryGroup (SourceSpace p) ℂ :=
  TaylorActualLCU.referenceMatrix_unitary (PauliDyadicWeights.weights p) 0 0 n

/-- The actual S is unitary even on dirty comparison work. No Hermiticity of
that full-space extension is needed or inferred. -/
theorem selectMatrix_unitary {n : ℕ} (p : PauliDyadicWeights.Packet n) :
    selectMatrix p ∈ Matrix.unitaryGroup (SourceSpace p) ℂ :=
  reflectionProgramMatrix_unitary _ (FinitePauliSourceWord.ordinarySelect_legal p)

theorem actualMatrix_unitary {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ) :
    actualMatrix p kH ∈ Matrix.unitaryGroup (SourceSpace p) ℂ :=
  reflectionProgramMatrix_unitary _ (FinitePauliSourceWord.ordinary_legal p kH)

/-- Chronological P; actual S; literal P-adjoint, on every physical column. -/
theorem actualMatrix_sandwich {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ) :
    actualMatrix p kH=(prepareMatrix p kH)ᴴ*selectMatrix p*prepareMatrix p kH := by
  unfold actualMatrix
  rw [FinitePauliSourceWord.ordinary]
  simp only [List.map_append,reflectionProgramMatrix_append]
  rw [interpret_wordAdjoint,reflectionAdjoint_matrix _ (FinitePauliSourceWord.prepare_legal p kH)]
  simp only [prepareMatrix,selectMatrix,Matrix.mul_assoc]

/-- The already proved whole-space operator error, at this actual source's
K=0,a=0 placement. Positive mass is unnecessary for this comparison. -/
theorem prepare_operator_error {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ) :
    ‖prepareMatrix p kH-referencePrepare p‖≤1/(2:ℝ)^kH :=
  TaylorPreparationOperator.automatic_operator_error (PauliDyadicWeights.weights p) kH 0 0 n

/-- Complete actual source versus reference-P / same actual SELECT / P-adjoint.
This is a full L2 operator bound on all physical inputs, including dirty or
entangled old work, with no dimension factor or assumed source-bias law. -/
theorem whole_source_error {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ) :
    ‖actualMatrix p kH-referenceSandwich p‖≤2*(1/(2:ℝ)^kH) := by
  rw [actualMatrix_sandwich,referenceSandwich]
  have hs := weight_sandwich_error (prepareMatrix p kH) (referencePrepare p) (selectMatrix p)
    (prepareMatrix_unitary p kH) (referencePrepare_unitary p) (selectMatrix_unitary p)
  exact hs.trans (mul_le_mul_of_nonneg_left (prepare_operator_error p kH) (by norm_num))

/-- Compression is contractive for any true supplied isometry. Identifying a
specific clean Pauli-source corner with that frame is not asserted here. -/
theorem compression_error {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ)
    {I : Type} [Fintype I] [DecidableEq I] (F : Matrix (SourceSpace p) I ℂ)
    (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) :
    ‖compress F (actualMatrix p kH) F-compress F (referenceSandwich p) F‖≤2*(1/(2:ℝ)^kH) :=
  (weight_compress_error F hF (actualMatrix p kH) (referenceSandwich p)).trans
    (whole_source_error p kH)

private theorem scale_nonneg_real {n : ℕ} (p : PauliDyadicWeights.Packet n) :
    (0:ℝ)≤(PauliDyadicWeights.scale p:ℝ) := by
  have hq : (0:ℚ)≤PauliDyadicWeights.scale p := by
    unfold PauliDyadicWeights.scale
    positivity
  exact (Rat.cast_nonneg (K := ℝ)).2 hq

/-- Scaling the same whole-space comparison by the actual computed mass.
The scale may be zero; this statement is not a positive-normalization encoding. -/
theorem scaled_whole_source_error {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ) :
    ‖(PauliDyadicWeights.scale p:ℝ) • actualMatrix p kH-
      (PauliDyadicWeights.scale p:ℝ) • referenceSandwich p‖≤
        2*(PauliDyadicWeights.scale p:ℝ)*(1/(2:ℝ)^kH) := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (scale_nonneg_real p)]
  exact (mul_le_mul_of_nonneg_left (whole_source_error p kH) (scale_nonneg_real p)).trans_eq
    (by ring)

/-- The same scaled bound after a generic isometric compression. A concrete
Hamiltonian interpretation requires the independently proved actual frame
and reference-corner identity; no such success law is assumed in this theorem. -/
theorem scaled_compression_error {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ)
    {I : Type} [Fintype I] [DecidableEq I] (F : Matrix (SourceSpace p) I ℂ)
    (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) :
    ‖(PauliDyadicWeights.scale p:ℝ) • compress F (actualMatrix p kH) F-
      (PauliDyadicWeights.scale p:ℝ) • compress F (referenceSandwich p) F‖≤
        2*(PauliDyadicWeights.scale p:ℝ)*(1/(2:ℝ)^kH) := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (scale_nonneg_real p)]
  exact (mul_le_mul_of_nonneg_left (compression_error p kH F hF) (scale_nonneg_real p)).trans_eq
    (by ring)

end QuantumAlgorithmResearch.DenseHistory.FinitePauliSourceApproximation

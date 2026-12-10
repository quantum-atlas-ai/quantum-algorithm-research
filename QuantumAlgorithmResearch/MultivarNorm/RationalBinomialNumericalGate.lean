module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSmallDilation
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialFrameExtension
public import QuantumAlgorithmResearch.MultivarNorm.JointMemory
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticCertificate
public import QuantumAlgorithmResearch.MultivarNorm.OneQueryMacro

@[expose] public section

open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Explicit original-auxiliary gate and exact macro actions -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The fixed work frame is isometric. -/
theorem binomial_work_isometry : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry binomialWorkFrame :=
  packing_memory_work_isometry quadraticFrame quadratic_frame_isometry

private theorem double_isometry : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry binomialDoubleFrame := by
  have hj : binomialWorkFrameᴴ*binomialWorkFrame=1 := binomial_work_isometry
  simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry, binomialDoubleFrame, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, hj, Matrix.fromBlocks_one]

private theorem double_clean : binomialDoubleFrame *
    oneQueryClean (1 : Matrix QuadraticPort QuadraticPort ℂ) = oneQueryClean binomialWorkFrame := by
  simp [binomialDoubleFrame, oneQueryClean, Matrix.fromBlocks_mul_fromRows]

private theorem double_clean_row : binomialDoubleFrameᴴ *
    oneQueryClean (1 : Matrix (PackingMemoryAux QuadraticAux (Fin 3))
      (PackingMemoryAux QuadraticAux (Fin 3)) ℂ) =
    oneQueryClean (1 : Matrix QuadraticPort QuadraticPort ℂ) * binomialWorkFrameᴴ := by
  simp [binomialDoubleFrame, oneQueryClean, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]

private theorem clean_compress {A : Type} [Fintype A] [DecidableEq A]
    (V : Matrix (A ⊕ A) (A ⊕ A) ℂ) :
    (oneQueryClean (1 : Matrix A A ℂ))ᴴ * V * oneQueryClean (1 : Matrix A A ℂ) =
      V.submatrix Sum.inl Sum.inl := by
  ext i j
  simp [oneQueryClean, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_sum_type, Matrix.one_apply]

/-- G72: explicit auxiliary-only gate, complete clean row and exact saved-bank action. -/
theorem binomial_numerical_gate (t : ℝ) (d u : ℂ) (ht : 0 ≤ t)
    (hu : ‖u‖ ≤ 1) (hd : t^2+‖d‖ ≤ 1) :
    let K := packingTransfer (reenteredQuadraticA u) (reenteredQuadraticH t u [])
      (reenteredQuadraticC t) d
    let D := binomialNumericalGate t d u
    D ∈ Matrix.unitaryGroup QuadraticWorkspace ℂ ∧
    (oneQueryClean binomialWorkFrame)ᴴ * D *
      oneQueryClean (1 : Matrix (PackingMemoryAux QuadraticAux (Fin 3))
        (PackingMemoryAux QuadraticAux (Fin 3)) ℂ) = K * binomialWorkFrameᴴ ∧
    D * oneQueryClean binomialSavedFrame = oneQueryClean binomialSavedFrame := by
  dsimp only
  refine ⟨binomial_extension_unitary _ _ double_isometry (binomial_small_unitary t d u ht hu hd), ?_, ?_⟩
  · rw [← double_clean, Matrix.conjTranspose_mul]
    dsimp only [binomialNumericalGate]
    rw [Matrix.mul_assoc (oneQueryClean (1 : Matrix QuadraticPort QuadraticPort ℂ))ᴴ
      binomialDoubleFrameᴴ (binomialFrameExtension _ _),
      binomial_extension_row _ _ double_isometry]
    simp only [Matrix.mul_assoc]
    rw [double_clean_row]
    simp only [← Matrix.mul_assoc]
    rw [clean_compress, binomial_small_corner t d u ht hd]
  · apply binomial_extension_fixed
    have hx : binomialWorkFrameᴴ * binomialSavedFrame = 0 :=
      packing_memory_work_saved quadraticFrame quadraticFrame
    simp [binomialDoubleFrame, oneQueryClean, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_mul_fromRows, hx]

end QuantumAlgorithmResearch.MultivarNorm

import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompilerInput
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual default reverse-row word, physical error and paid resources

The concrete input embedding transports the already proved product hybrid
to the source-derived reverse-row isometry. All failure outputs remain.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

theorem denseCompiler_reverse_error {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
    (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (hstationary : ∀ a, ∑ x, P a x * π x = π a) (precision : ℕ) :
    ‖(finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) *
      denseCompilerInput n precision - denseReverseRowMatrix P π precision) ⊗ₖ
      (1 : Matrix R R ℂ)‖ ≤ 1/((2^precision : ℕ) : ℝ) := by
  let s := rowAddressBits n
  let q := rowSelectorBits n precision
  let W := finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision)
  let U := denseCompilerIdeal P π precision
  let E := denseCompilerInput n precision
  let V := denseReverseRowMatrix P π precision
  let J := denseCompilerFrameInput n precision
  let H := workColumns (compilerFlag s q) (compilerWork s q) (W-U) *
    workZeroProjector (compilerLabel s q) (compilerFlag s q) (compilerWork s q) *
    workExtraProjector (compilerFlag s q) (compilerWork s q) (compilerExtra s q)
  have hf : H*J = W*E-V := by
    calc
      _ = (W-U)*E := compiler_error_input_factor n precision (W-U)
      _ = W*E-V := by
        rw [Matrix.sub_mul]
        exact congrArg (fun B => W*E-B) (denseCompilerIdeal_mul_input P π hP hπ hstationary precision)
  have hk : (W*E-V) ⊗ₖ (1 : Matrix R R ℂ) =
      (H ⊗ₖ (1 : Matrix R R ℂ)) * (J ⊗ₖ (1 : Matrix R R ℂ)) := by
    simpa only [Matrix.one_mul, hf] using
      Matrix.mul_kronecker_mul H J (1 : Matrix R R ℂ) (1 : Matrix R R ℂ)
  have he : ‖H ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1/((2^precision : ℕ) : ℝ) :=
    (denseCompiler_endpoint (R := R) P π hP hπ precision).2.2.2.2.2
  have hj : ‖J ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1 := denseCompilerFrameInput_reference_norm n precision
  change ‖(W*E-V) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ _
  rw [hk]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hj).trans he)

theorem denseCompiler_actual_input_isometry {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x) (precision : ℕ) :
    (finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) *
      denseCompilerInput n precision)ᴴ *
      (finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) *
        denseCompilerInput n precision) = 1 := by
  have hu : (finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision))ᴴ *
      finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) = 1 :=
    Unitary.star_mul_self_of_mem (denseCompiler_endpoint (R := Unit) P π hP hπ precision).2.1
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (denseCompilerInput n precision)ᴴ *
        ((finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision))ᴴ *
          finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision)) *
        denseCompilerInput n precision := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hu]; simpa using denseCompilerInput_isometry n precision

/-- Same actual word, exact fees, physical isometries and full-output error.
No layout, numerical-accuracy, output-cleanup or isometry certificate input. -/
theorem denseCompiler_reverse_endpoint {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
    (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (hstationary : ∀ a, ∑ x, P a x * π x = π a) (precision : ℕ) :
    let s := rowAddressBits n
    let q := rowSelectorBits n precision
    finiteWordLegal (denseCompilerWidth n precision) (denseCompilerCode P π precision) = true ∧
    finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) ∈
      Matrix.unitaryGroup (Reg (denseCompilerWidth n precision)) ℂ ∧
    QueryCount (finiteCodeCircuit (denseCompilerWidth n precision) (denseCompilerCode P π precision)) = 0 ∧
    GateCount (finiteCodeCircuit (denseCompilerWidth n precision) (denseCompilerCode P π precision)) =
      denseCompilerCost P π precision ∧
    denseCompilerCost P π precision ≤ rowRotationSlots n *
      (2*(32*(2*s)+1)+17*(36*q*(32*q+1)+134*q+186)) ∧
    (denseReverseRowMatrix P π precision)ᴴ * denseReverseRowMatrix P π precision = 1 ∧
    (finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) *
      denseCompilerInput n precision)ᴴ *
      (finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) *
        denseCompilerInput n precision) = 1 ∧
    ‖(finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) *
      denseCompilerInput n precision - denseReverseRowMatrix P π precision) ⊗ₖ
      (1 : Matrix R R ℂ)‖ ≤ 1/((2^precision : ℕ) : ℝ) := by
  have h := denseCompiler_endpoint (R := R) P π hP hπ precision
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
    denseReverseRowMatrix_isometry P π hP hπ hstationary precision,
    denseCompiler_actual_input_isometry P π hP hπ precision,
    denseCompiler_reverse_error P π hP hπ hstationary precision⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

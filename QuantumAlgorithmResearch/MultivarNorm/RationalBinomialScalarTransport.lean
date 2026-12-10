module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialFrameExtension
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
public import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
public import Qatlib.Concepts.OperatorErrors.Robustness

@[expose] public section

open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore

/-! # Error transport through fixed auxiliary wiring -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- Isometric embedding cannot increase full operator error. -/
theorem binomial_sandwich_norm {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (F : Matrix A B ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) (M : Matrix B B ℂ) :
    ‖F*M*Fᴴ‖ ≤ ‖M‖ := by
  have hf := isometry_norm_le hF
  have hf' : ‖Fᴴ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose] using hf
  have hfm : ‖F*M‖ ≤ ‖M‖ :=
    (Matrix.l2_opNorm_mul F M).trans (by nlinarith [norm_nonneg M])
  exact (Matrix.l2_opNorm_mul (F*M) Fᴴ).trans (by nlinarith [norm_nonneg (F*M)])

/-- The complementary identity is fixed, not approximated. -/
theorem binomial_extension_error {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (F : Matrix A B ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F)
    (V W : Matrix B B ℂ) : ‖binomialFrameExtension F V-binomialFrameExtension F W‖ ≤ ‖V-W‖ := by
  have he : binomialFrameExtension F V-binomialFrameExtension F W = F*(V-W)*Fᴴ := by
    simp only [binomialFrameExtension,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [he]
  exact binomial_sandwich_norm F hF (V-W)

theorem binomial_blocks_unitary {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (U : Matrix A A ℂ) (V : Matrix B B ℂ)
    (hU : U ∈ Matrix.unitaryGroup A ℂ) (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    Matrix.fromBlocks U 0 0 V ∈ Matrix.unitaryGroup (A ⊕ B) ℂ := by
  have hu : Uᴴ*U=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hv : Vᴴ*V=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hu, hv, Matrix.fromBlocks_one]

/-- An additive direct-sum bound suffices without a dimension-dependent factor. -/
theorem binomial_blocks_error {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (U U' : Matrix A A ℂ) (V V' : Matrix B B ℂ) :
    ‖Matrix.fromBlocks U 0 0 V-Matrix.fromBlocks U' 0 0 V'‖ ≤ ‖U-U'‖+‖V-V'‖ := by
  let L : Matrix (A ⊕ B) A ℂ := Matrix.fromRows 1 0
  let R : Matrix (A ⊕ B) B ℂ := Matrix.fromRows 0 1
  have hL : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry L := by
    simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry,L,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromRows]
  have hR : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry R := by
    simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry,R,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromRows]
  have he : Matrix.fromBlocks U 0 0 V-Matrix.fromBlocks U' 0 0 V' =
      L*(U-U')*Lᴴ+R*(V-V')*Rᴴ := by
    simp only [L,R,Matrix.fromRows_mul,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.conjTranspose_one,Matrix.conjTranspose_zero,Matrix.one_mul,Matrix.zero_mul]
    ext i j
    cases i <;> cases j <;> simp
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (binomial_sandwich_norm L hL _) (binomial_sandwich_norm R hR _))

end QuantumAlgorithmResearch.MultivarNorm

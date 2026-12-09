import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LayeredPairedFibre
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransferAccess
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.ProjectedUnitaryEncoding

/-! Original single-axis reduced transfer and actual existing access word.
The full rectangular map is defined first; its fibre is extracted after the
actual two Fourier frames, then parity-reindexed. No correction coefficient
is used to define a physical map. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Kronecker

noncomputable def q1LayeredReducedXTransfer (N ny : ℕ) :
    Matrix (Fin (2*N) × Fin ny) (Fin N × Fin ny) ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) • q1LayeredRawXTransfer N ny

noncomputable def q1LayeredFourierXTransferFibre (N ny : ℕ) [NeZero ny]
    (k : Fin ny) : Matrix (Fin N ⊕ Fin N) (Fin N) ℂ :=
  ((q1LayeredTransverseFourier (2*N) ny)ᴴ *
      q1LayeredReducedXTransfer N ny * q1LayeredTransverseFourier N ny).submatrix
    (fun i => (q1CellParityEquiv N i,k)) (fun j => (j,k))

/-- Actual single-axis interpolation intertwines the two transverse frames.
The unchanged transverse axis contributes QFT^H QFT=1. -/
theorem q1_layered_reduced_x_fourier (N ny : ℕ) [NeZero ny] :
    (q1LayeredTransverseFourier (2*N) ny)ᴴ *
      q1LayeredReducedXTransfer N ny * q1LayeredTransverseFourier N ny =
        q1LayeredReducedXTransfer N ny := by
  have hu := (q1_grid_fourier_unitary ny).1
  simp only [q1LayeredReducedXTransfer,q1LayeredRawXTransfer,
    q1LayeredTransverseFourier,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.mul_smul,Matrix.smul_mul,
    ←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,hu]

/-- This derived fibre is the exact alpha X target of the existing single-axis
access word, after reindexing only the fine output columns of its left frame. -/
theorem q1_layered_reduced_x_fibre (N ny : ℕ) [NeZero ny] (k : Fin ny) :
    q1LayeredFourierXTransferFibre N ny k =
      (1 / (Real.sqrt 2 : ℂ)) • q1PairedCellParityTransfer N := by
  rw [q1LayeredFourierXTransferFibre,q1_layered_reduced_x_fourier]
  ext i j
  simp only [q1LayeredReducedXTransfer,q1LayeredRawXTransfer,
    q1PairedCellParityTransfer,Matrix.submatrix_apply,Matrix.smul_apply,
    Matrix.kronecker_apply,Matrix.one_apply,ite_true,mul_one,id_eq]

private theorem reduced_x_alpha_star :
    star (1 / (Real.sqrt 2 : ℂ)) = (1 / (Real.sqrt 2 : ℂ)) := by
  simp only [star_div₀,star_one,Complex.star_def,Complex.conj_ofReal]

private theorem reduced_x_alpha_sq :
    (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1/2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ)*(Real.sqrt 2 : ℂ) = (2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [one_div,←mul_inv,hs]

/-- Reduced Galerkin is derived from the raw physical rectangular cell sum
and the two normalization factors. This is valid for arbitrary complex a. -/
theorem q1_layered_reduced_x_galerkin (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℂ) :
    (q1LayeredReducedXTransfer N ny)ᴴ *
      q1LayeredCellOperator2D (2*N) ny (fun t => a (q1CoarseFloor t)) *
        q1LayeredReducedXTransfer N ny = q1LayeredCellOperator2D N ny a := by
  unfold q1LayeredReducedXTransfer
  rw [Matrix.conjTranspose_smul]
  simp only [reduced_x_alpha_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [reduced_x_alpha_sq,q1_layered_cell_x_galerkin,smul_smul]
  norm_num

/-- Every middle matrix, including a coarse inverse once separately certified,
gets the literal one-half coefficient from the derived physical fibre map. -/
theorem q1_layered_reduced_x_sandwich (N ny : ℕ) [NeZero ny]
    (k : Fin ny) (B : Matrix (Fin N) (Fin N) ℂ) :
    q1LayeredFourierXTransferFibre N ny k * B *
        (q1LayeredFourierXTransferFibre N ny k)ᴴ =
      (1/2 : ℂ) • (q1PairedCellParityTransfer N * B *
        (q1PairedCellParityTransfer N)ᴴ) := by
  rw [q1_layered_reduced_x_fibre,Matrix.conjTranspose_smul]
  simp only [reduced_x_alpha_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,reduced_x_alpha_sq]

/-- Column relabel only: this changes the mathematical output coordinate of
an existing frame, without changing U, its actual gates or any work bit. -/
noncomputable def q1LayeredTransferParityLeftFrame (n : ℕ) :
    Matrix (Reg (q1TransferShiftWidth n))
      (Fin (q1TransferAccessNodes n) ⊕ Fin (q1TransferAccessNodes n)) ℂ :=
  (q1TransferAccessLeftFrame n).submatrix id (q1CellParityEquiv (q1TransferAccessNodes n))

theorem q1_layered_transfer_parity_left_isometry (n : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1LayeredTransferParityLeftFrame n) := by
  have h := (q1_transfer_access_frames n).1
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry at h ⊢
  unfold q1LayeredTransferParityLeftFrame
  rw [Matrix.conjTranspose_submatrix,
    ←Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,h]
  exact Matrix.submatrix_one_equiv _

/-- Direct consumer of the original exact corner theorem. -/
theorem q1_layered_transfer_parity_corner (n : ℕ) :
    (q1LayeredTransferParityLeftFrame n)ᴴ *
      reflectionProgramMatrix (q1TransferAccessSteps n) * q1TransferAccessRightFrame n =
        (1 / (Real.sqrt 2 : ℂ)) • q1PairedCellParityTransfer (q1TransferAccessNodes n) := by
  unfold q1LayeredTransferParityLeftFrame
  rw [Matrix.conjTranspose_submatrix]
  change (q1TransferAccessLeftFrame n)ᴴ.submatrix
      (q1CellParityEquiv (q1TransferAccessNodes n)) id *
      (reflectionProgramMatrix (q1TransferAccessSteps n)).submatrix id id *
      (q1TransferAccessRightFrame n).submatrix id id = _
  rw [←Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    ←Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,q1_transfer_access_corner]
  ext i j
  rfl

/-- Exact existing executed word, unchanged workspace and right frame,
with only fine-output column relabeling of the left frame. -/
theorem q1_layered_transfer_fibre_access (n ny : ℕ) [NeZero ny] (k : Fin ny) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding
      (q1LayeredFourierXTransferFibre (q1TransferAccessNodes n) ny k)
      (reflectionProgramMatrix (q1TransferAccessSteps n))
      (q1LayeredTransferParityLeftFrame n) (q1TransferAccessRightFrame n) 1 0 := by
  rw [q1_layered_reduced_x_fibre]
  have hB := q1_transfer_access_block_encoding n
  apply Qatlib.Concepts.BlockEncoding.ProjectedUnitaryEncoding.toBlockEncoding
  refine ⟨hB.unitary,q1_layered_transfer_parity_left_isometry n,hB.right_isometry,?_⟩
  exact q1_layered_transfer_parity_corner n

/-- Correction formed from the actual rectangular Fourier-transformed
single-axis reduced transfer, rather than inserting a half coefficient. -/
noncomputable def q1LayeredOriginalRitzFibre (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℂ) (k : Fin ny) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  (q1LayeredPairedFineFibre N ny a k)⁻¹ -
    q1LayeredFourierXTransferFibre N ny k * (q1LayeredCellFibre N ny a k)⁻¹ *
      (q1LayeredFourierXTransferFibre N ny k)ᴴ

/-- The physical transfer fibre is exactly the parity-reindexed normalized
original interpolator, with no extra volume assumption. -/
theorem q1_layered_original_ritz_fibre (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℂ) (k : Fin ny) :
    q1LayeredOriginalRitzFibre N ny a k = q1LayeredPairedRitzFibre N ny a k := by
  unfold q1LayeredOriginalRitzFibre q1LayeredPairedRitzFibre
  rw [q1_layered_reduced_x_fibre,q1_layered_paired_reduced_transfer]

/-- The actual original physical correction has the inverse fine spacing and
transverse consistent-mass factor. Zero frequency remains a separate Green. -/
theorem q1_layered_original_ritz_factor (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℝ) (ell : ℝ) (hell : 0 < ell) (ha : ∀ c, ell ≤ a c)
    (k : Fin ny) (hk : k ≠ 0) :
    q1LayeredOriginalRitzFibre N ny (fun c => (a c : ℂ)) k =
      ((q1LayeredPairedScale N ny k : ℂ)⁻¹) •
        q1PairedCellRitzCorrection N (fun c => (a c : ℂ))
          (q1LayeredTransverseShift (2*N) ny k : ℂ) := by
  rw [q1_layered_original_ritz_fibre]
  exact q1_layered_paired_ritz_factor N ny a ell hell ha k hk

end QuantumAlgorithmResearch.RitzQuantumAccess

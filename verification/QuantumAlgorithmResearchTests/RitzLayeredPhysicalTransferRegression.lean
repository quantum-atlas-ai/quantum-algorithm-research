import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LayeredPairedTransfer
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding

/- Independent complete type restatements and physical-coordinate/aspect-ratio
consumers, using default Lean limits. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Kronecker ComplexOrder
set_option autoImplicit false

private theorem expected_reduced_transfer : ∀ N : ℕ,
    q1LayeredPairedReducedTransfer N =
      (1/(Real.sqrt 2 : ℂ)) • q1PairedCellParityTransfer N :=
  q1_layered_paired_reduced_transfer

private theorem expected_reduced_compression : ∀ (N : ℕ)
    (A : Matrix (Fin N) (Fin N) ℂ),
    q1LayeredPairedReducedTransfer N * A * (q1LayeredPairedReducedTransfer N)ᴴ =
      (1/2 : ℂ) • (q1PairedCellParityTransfer N*A*(q1PairedCellParityTransfer N)ᴴ) :=
  q1_layered_paired_reduced_compression

private theorem expected_fine_factor : ∀ (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℂ) (k : Fin ny),
    q1LayeredPairedFineFibre N ny a k = (q1LayeredPairedScale N ny k : ℂ) •
      q1PairedCellParityPencil N a (q1LayeredTransverseShift (2*N) ny k : ℂ) :=
  q1_layered_paired_fine_factor

private theorem expected_coarse_factor : ∀ (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℂ) (k : Fin ny),
    q1LayeredCellFibre N ny a k = ((q1LayeredPairedScale N ny k : ℂ)/2) •
      q1PairedCellCoarseGram N a (q1LayeredTransverseShift (2*N) ny k : ℂ) :=
  q1_layered_paired_coarse_factor

private theorem expected_scale_positive : ∀ (N ny : ℕ) [NeZero N] [NeZero ny]
    (k : Fin ny), 0 < q1LayeredPairedScale N ny k := q1_layered_paired_scale_pos

private theorem expected_nonzero_shift : ∀ (N ny : ℕ) [NeZero N] [NeZero ny]
    (k : Fin ny) (_hk : k ≠ 0), 0 < q1LayeredTransverseShift (2*N) ny k :=
  q1_layered_paired_shift_pos

private theorem expected_paired_factor : ∀ (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℝ) (ell : ℝ) (_hell : 0 < ell) (_ha : ∀ c, ell ≤ a c)
    (k : Fin ny) (_hk : k ≠ 0),
    q1LayeredPairedRitzFibre N ny (fun c => (a c : ℂ)) k =
      ((q1LayeredPairedScale N ny k : ℂ)⁻¹) •
        q1PairedCellRitzCorrection N (fun c => (a c : ℂ))
          (q1LayeredTransverseShift (2*N) ny k : ℂ) := q1_layered_paired_ritz_factor

private theorem expected_fourier_transfer : ∀ (N ny : ℕ) [NeZero ny],
    (q1LayeredTransverseFourier (2*N) ny)ᴴ * q1LayeredReducedXTransfer N ny *
      q1LayeredTransverseFourier N ny = q1LayeredReducedXTransfer N ny :=
  q1_layered_reduced_x_fourier

private theorem expected_transfer_fibre : ∀ (N ny : ℕ) [NeZero ny]
    (k : Fin ny),
    q1LayeredFourierXTransferFibre N ny k =
      (1 / (Real.sqrt 2 : ℂ)) • q1PairedCellParityTransfer N := q1_layered_reduced_x_fibre

private theorem expected_physical_galerkin : ∀ (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℂ),
    (q1LayeredReducedXTransfer N ny)ᴴ *
      q1LayeredCellOperator2D (2*N) ny (fun t => a (q1CoarseFloor t)) *
        q1LayeredReducedXTransfer N ny = q1LayeredCellOperator2D N ny a :=
  q1_layered_reduced_x_galerkin

private theorem expected_physical_sandwich : ∀ (N ny : ℕ) [NeZero ny]
    (k : Fin ny) (B : Matrix (Fin N) (Fin N) ℂ),
    q1LayeredFourierXTransferFibre N ny k * B *
        (q1LayeredFourierXTransferFibre N ny k)ᴴ =
      (1/2 : ℂ) • (q1PairedCellParityTransfer N * B * (q1PairedCellParityTransfer N)ᴴ) :=
  q1_layered_reduced_x_sandwich

private theorem expected_left_frame : ∀ n : ℕ,
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1LayeredTransferParityLeftFrame n) :=
  q1_layered_transfer_parity_left_isometry

private theorem expected_access_corner : ∀ n : ℕ,
    (q1LayeredTransferParityLeftFrame n)ᴴ *
      reflectionProgramMatrix (q1TransferAccessSteps n) * q1TransferAccessRightFrame n =
        (1 / (Real.sqrt 2 : ℂ)) • q1PairedCellParityTransfer (q1TransferAccessNodes n) :=
  q1_layered_transfer_parity_corner

private theorem expected_access : ∀ (n ny : ℕ) [NeZero ny] (k : Fin ny),
    Qatlib.Concepts.BlockEncoding.BlockEncoding
      (q1LayeredFourierXTransferFibre (q1TransferAccessNodes n) ny k)
      (reflectionProgramMatrix (q1TransferAccessSteps n))
      (q1LayeredTransferParityLeftFrame n) (q1TransferAccessRightFrame n) 1 0 :=
  q1_layered_transfer_fibre_access

private theorem expected_original_identity : ∀ (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℂ) (k : Fin ny),
    q1LayeredOriginalRitzFibre N ny a k = q1LayeredPairedRitzFibre N ny a k :=
  q1_layered_original_ritz_fibre

private theorem expected_original_factor : ∀ (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℝ) (ell : ℝ) (_hell : 0 < ell) (_ha : ∀ c, ell ≤ a c)
    (k : Fin ny) (_hk : k ≠ 0),
    q1LayeredOriginalRitzFibre N ny (fun c => (a c : ℂ)) k =
      ((q1LayeredPairedScale N ny k : ℂ)⁻¹) •
        q1PairedCellRitzCorrection N (fun c => (a c : ℂ))
          (q1LayeredTransverseShift (2*N) ny k : ℂ) := q1_layered_original_ritz_factor

-- Independent check that the implemented P really has its physical Fourier
-- definition, and that only fine-output columns of the original left port move.
example (N ny : ℕ) [NeZero ny] (k : Fin ny) :
    q1LayeredFourierXTransferFibre N ny k =
      ((q1LayeredTransverseFourier (2*N) ny)ᴴ *
        ((1/(Real.sqrt 2 : ℂ)) • (q1GridInterpolation N ⊗ₖ
          (1 : Matrix (Fin ny) (Fin ny) ℂ))) * q1LayeredTransverseFourier N ny).submatrix
        (fun i => (q1CellParityEquiv N i,k)) (fun j => (j,k)) := rfl

example (n : ℕ) : q1LayeredTransferParityLeftFrame n =
    (q1TransferAccessLeftFrame n).submatrix id (q1CellParityEquiv (2^n)) := rfl

-- The complete original inverse difference, expanded at its physical P
-- consumer. No inverse-unit/target/correct-coarse proposition is an input.
example (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℝ) (ell : ℝ) (hell : 0 < ell) (ha : ∀ c, ell ≤ a c)
    (k : Fin ny) (hk : k ≠ 0) :
    let P := ((q1LayeredTransverseFourier (2*N) ny)ᴴ *
      q1LayeredReducedXTransfer N ny * q1LayeredTransverseFourier N ny).submatrix
        (fun i => (q1CellParityEquiv N i,k)) (fun j => (j,k))
    (q1LayeredPairedFineFibre N ny (fun c => (a c : ℂ)) k)⁻¹ -
      P * (q1LayeredCellFibre N ny (fun c => (a c : ℂ)) k)⁻¹ * Pᴴ =
      ((q1LayeredPairedScale N ny k : ℂ)⁻¹) •
        q1PairedCellRitzCorrection N (fun c => (a c : ℂ))
          (q1LayeredTransverseShift (2*N) ny k : ℂ) := by
  exact q1_layered_original_ritz_factor N ny a ell hell ha k hk

private theorem ny4_nyquist_cos : q1PeriodicCos 4 (2 : Fin 4) = -1 := by
  change Real.cos (2*Real.pi*2/4) = -1
  rw [show (2 : ℝ)*Real.pi*2/4 = Real.pi by ring,Real.cos_pi]

private theorem ny4_nyquist_tau : q1LayeredTransverseShift 2 4 (2 : Fin 4) = 48 := by
  norm_num [q1LayeredTransverseShift,ny4_nyquist_cos]

private theorem ny4_nyquist_scale : q1LayeredPairedScale 1 4 (2 : Fin 4) = 4/3 := by
  norm_num [q1LayeredPairedScale,ny4_nyquist_cos]

-- An actual physical non-square case lies outside tau<=24, yet the theorem
-- still applies because its finite matrix identity has no such guard.
example : q1LayeredOriginalRitzFibre 1 4 (fun _ => (7/3 : ℂ)) 2 =
    (3/4 : ℂ) • q1PairedCellRitzCorrection 1 (fun _ => (7/3 : ℂ)) 48 := by
  have h := q1_layered_original_ritz_factor 1 4 (fun _ => (7/3 : ℝ)) 1
    (by norm_num) (by intro c; norm_num) (2 : Fin 4) (by decide)
  have hr : ((q1LayeredPairedScale 1 4 (2 : Fin 4) : ℂ)⁻¹) = (3/4 : ℂ) := by
    rw [ny4_nyquist_scale]
    norm_num
  have ht : (q1LayeredTransverseShift (2*1) 4 (2 : Fin 4) : ℂ) = 48 := by
    rw [ny4_nyquist_tau]
    norm_num
  simpa only [hr,ht,Complex.ofReal_div,Complex.ofReal_ofNat] using h

-- Physical fine and independently assembled coarse numeric corners. The
-- values are independent of the unit-scaled Ritz correction's inverse proof.
example : q1LayeredPairedFineFibre 1 4 (fun _ => (7/3 : ℂ)) 2
    (Sum.inl 0) (Sum.inl 0) = 952/9 := by
  rw [q1_layered_paired_fine_factor]
  norm_num only [ny4_nyquist_tau,ny4_nyquist_scale]
  rw [q1_paired_cell_parity_blocks]
  norm_num [q1CoarseEndpointDiagonal,q1Prev]

example : q1LayeredPairedFineFibre 1 4 (fun _ => (7/3 : ℂ)) 2
    (Sum.inl 0) (Sum.inr 0) = 392/9 := by
  rw [q1_layered_paired_fine_factor]
  norm_num only [ny4_nyquist_tau,ny4_nyquist_scale]
  rw [q1_paired_cell_parity_blocks]
  norm_num [q1CoarseCellCoupling,q1Prev]

example : q1LayeredCellFibre 1 4 (fun _ => (7/3 : ℂ)) 2 0 0 = 448/3 := by
  rw [q1_layered_paired_coarse_factor]
  norm_num only [ny4_nyquist_tau,ny4_nyquist_scale]
  unfold q1PairedCellCoarseGram
  rw [q1_paired_cell_parity_coarse]
  norm_num [q1WeightedCellEdge,q1WeightedCellMass,q1CellEvaluation,
    q1CellLocalEdge,q1CellLocalMass,Matrix.mul_apply,Matrix.transpose_apply,
    Fin.sum_univ_two,q1Next]

-- Zero label classification remains literal and does not assert any inverse.
example (N ny : ℕ) [NeZero N] [NeZero ny] : q1LayeredTransverseShift (2*N) ny 0 = 0 :=
  (q1_layered_transverse_certificates (2*N) ny 0).2.2.2.2.mpr rfl

example (k : Fin 1) : k = 0 := by fin_cases k; rfl

-- The transfer theorem covers k=0 too; that fact alone supplies no Green,
-- no full singular inverse, and no zero mask.
example : q1LayeredFourierXTransferFibre 1 4 0 = q1LayeredFourierXTransferFibre 1 4 2 := by
  rw [q1_layered_reduced_x_fibre,q1_layered_reduced_x_fibre]

-- The original physical zero fibre is actually singular already on one
-- coarse longitudinal cell; the positive-shift inverse theorem cannot cover it.
example : ¬ IsUnit (q1LayeredCellFibre 1 4 (fun _ => 1) 0) := by
  have hz : q1LayeredCellFibre 1 4 (fun _ => 1) 0 = 0 := by
    ext i j
    fin_cases i; fin_cases j
    change ((q1LayeredTransverseFourier 1 4)ᴴ *
      q1LayeredCellOperator2D 1 4 (fun _ => 1) *
        q1LayeredTransverseFourier 1 4) (0,0) (0,0) = 0
    rw [q1_layered_cell_fourier_zero]
    norm_num [q1WeightedCellEdge,q1CellEvaluation,q1CellLocalEdge,
      Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,q1Next]
  rw [hz]
  exact not_isUnit_zero

#print axioms q1_layered_paired_reduced_transfer
#print axioms q1_layered_paired_reduced_compression
#print axioms q1_layered_paired_fine_factor
#print axioms q1_layered_paired_coarse_factor
#print axioms q1_layered_paired_scale_pos
#print axioms q1_layered_paired_shift_pos
#print axioms q1_layered_paired_ritz_factor
#print axioms q1_layered_reduced_x_fourier
#print axioms q1_layered_reduced_x_fibre
#print axioms q1_layered_reduced_x_galerkin
#print axioms q1_layered_reduced_x_sandwich
#print axioms q1_layered_transfer_parity_left_isometry
#print axioms q1_layered_transfer_parity_corner
#print axioms q1_layered_transfer_fibre_access
#print axioms q1_layered_original_ritz_fibre
#print axioms q1_layered_original_ritz_factor
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests

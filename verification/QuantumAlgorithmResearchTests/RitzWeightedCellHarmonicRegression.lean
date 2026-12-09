import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellHarmonic
set_option backward.isDefEq.respectTransparency false
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

private theorem expected_even : ∀ (N : ℕ) [NeZero N],
    (q1PairedCellParityTransfer N).toRows₁ = 1 := q1_paired_cell_transfer_even

private theorem expected_odd : ∀ (N : ℕ) [NeZero N] (a : Fin N → ℂ)
    (_ha : ∀ c, a c ≠ 0),
    (q1PairedCellParityTransfer N).toRows₂ = (1/2 : ℂ) •
      ((q1CoarseCellDiagonal N a)⁻¹ * (q1CoarseCellCoupling N a)ᵀ) :=
  q1_paired_cell_transfer_odd

private theorem expected_blocks : ∀ (N : ℕ) [NeZero N] (a : Fin N → ℂ)
    (_ha : ∀ c, a c ≠ 0),
    q1PairedCellParityTransfer N = Matrix.fromRows 1
      ((1/2 : ℂ) • ((q1CoarseCellDiagonal N a)⁻¹ *
        (q1CoarseCellCoupling N a)ᵀ)) := q1_paired_cell_transfer_blocks

private theorem expected_physical_blocks :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (_ha : ∀ c, a c ≠ 0),
    q1PairedCellParityTransfer N = Matrix.fromRows 1
      ((1/2 : ℂ) • ((q1CoarseCellDiagonal N (fun c => (a c : ℂ)))⁻¹ *
        (q1CoarseCellCoupling N (fun c => (a c : ℂ)))ᴴ)) :=
  q1_paired_cell_transfer_physical_blocks

private theorem expected_harmonic : ∀ (N : ℕ) [NeZero N] (a : Fin N → ℂ)
    (tau : ℂ) (_ha : ∀ c, a c ≠ 0) (_ht : 1+tau/3 ≠ 0),
    q1PairedCellParityTransfer N = q1PairedCellHarmonic N a tau +
      tau • (q1PairedCellOddInjection N * q1PairedCellHarmonicCorrection N a tau) :=
  q1_paired_cell_transfer_harmonic

private theorem expected_difference : ∀ (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) (_ha : ∀ c, a c ≠ 0) (_ht : 1+tau/3 ≠ 0),
    (q1PairedCellParityTransfer N)ᴴ * q1PairedCellParityPencil N a tau *
      q1PairedCellParityTransfer N = q1PairedCellSchur N a tau +
        (tau^2/(8*(1+tau/3))) •
          (q1CoarseCellCoupling N a * (q1CoarseCellDiagonal N a)⁻¹ *
            (q1CoarseCellCoupling N a)ᵀ) := q1_paired_cell_coarse_schur_difference

private theorem expected_odd_block : ∀ (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ),
    q1PairedCellOddBlock N a tau = (2*(1+tau/3)) • q1CoarseCellDiagonal N a :=
  q1_paired_cell_odd_block

private theorem expected_odd_unit : ∀ (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) (_ha : ∀ c, a c ≠ 0) (_ht : 1+tau/3 ≠ 0),
    IsUnit (q1PairedCellOddBlock N a tau) := q1_paired_cell_odd_block_isUnit

private theorem expected_actual_K : ∀ (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) (_ha : ∀ c, a c ≠ 0) (_ht : 1+tau/3 ≠ 0),
    q1PairedCellHarmonic N a tau = Matrix.fromRows 1
      (-((q1PairedCellOddBlock N a tau)⁻¹ *
        (q1PairedCellParityPencil N a tau).toBlocks₂₁)) :=
  q1_paired_cell_harmonic_actual_blocks

private theorem expected_action : ∀ (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) (_ha : ∀ c, a c ≠ 0) (_ht : 1+tau/3 ≠ 0),
    q1PairedCellParityPencil N a tau * q1PairedCellHarmonic N a tau =
      Matrix.fromRows (q1PairedCellSchur N a tau) 0 := q1_paired_cell_harmonic_action

private theorem expected_physical_inverse : ∀ (N : ℕ) [NeZero N]
    (a : Fin N → ℝ) (ell tau : ℝ) (_hell : 0 < ell) (_htau : 0 < tau)
    (_ha : ∀ c, ell ≤ a c),
    (q1PairedCellParityPencil N (fun c => (a c : ℂ)) (tau : ℂ))⁻¹ =
      q1PairedCellHarmonic N (fun c => (a c : ℂ)) (tau : ℂ) *
        (q1PairedCellSchur N (fun c => (a c : ℂ)) (tau : ℂ))⁻¹ *
        (q1PairedCellHarmonic N (fun c => (a c : ℂ)) (tau : ℂ))ᴴ +
      q1PairedCellOddInjection N *
        (q1PairedCellOddBlock N (fun c => (a c : ℂ)) (tau : ℂ))⁻¹ *
        (q1PairedCellOddInjection N)ᴴ := q1_paired_cell_physical_harmonic_inverse

-- Zero shift identifies interpolation with the harmonic comparison map,
-- without asserting an ordinary inverse for the singular fine operator.
example (N : ℕ) [NeZero N] (a : Fin N → ℂ) (ha : ∀ c, a c ≠ 0) :
    q1PairedCellParityTransfer N = q1PairedCellHarmonic N a 0 := by
  have h := q1_paired_cell_transfer_harmonic N a 0 ha (by norm_num)
  simpa using h

-- The tau6 harmonic odd row vanishes; original interpolation does not.
example (a : Fin 2 → ℂ) : (q1PairedCellHarmonic 2 a 6).toRows₂ = 0 := by
  norm_num [q1PairedCellHarmonic]

example : (q1PairedCellParityTransfer 1).toRows₂ 0 0 = 1 := by
  rw [q1_paired_cell_transfer_odd 1 (fun _ => 1) (by simp)]
  rw [q1_coarse_cell_diagonal_inverse 1 (fun _ => 1) (by simp)]
  norm_num [q1CoarseCellCoupling,Matrix.mul_apply,Matrix.transpose_apply,q1Prev]

-- The signed harmonic row at tau12 retains its true constant component.
example : (q1PairedCellHarmonic 1 (fun _ => 1) 12).toRows₂ 0 0 = -1/5 := by
  unfold q1PairedCellHarmonic
  rw [q1_coarse_cell_diagonal_inverse 1 (fun _ => 1) (by simp)]
  norm_num [q1CoarseCellCoupling,Matrix.mul_apply,Matrix.transpose_apply,q1Prev]

-- The full original positive-shift matrix retains the constant load even
-- when the harmonic odd row vanishes.
example : q1PairedCellParityPencil 1 (fun _ => (7/3 : ℂ)) 6 =
    (14 : ℂ) • 1 := by
  rw [q1_paired_cell_parity_blocks]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [q1CoarseEndpointDiagonal,q1CoarseCellDiagonal,q1CoarseCellCoupling,q1Prev,
        Matrix.one_apply]

#print axioms q1_paired_cell_odd_block
#print axioms q1_paired_cell_odd_block_isUnit
#print axioms q1_paired_cell_harmonic_actual_blocks
#print axioms q1_paired_cell_harmonic_action
#print axioms q1_paired_cell_physical_harmonic_inverse
#print axioms q1_paired_cell_transfer_even
#print axioms q1_paired_cell_transfer_odd
#print axioms q1_paired_cell_transfer_blocks
#print axioms q1_paired_cell_transfer_physical_blocks
#print axioms q1_paired_cell_transfer_harmonic
#print axioms q1_paired_cell_coarse_schur_difference
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests

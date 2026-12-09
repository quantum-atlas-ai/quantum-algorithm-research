import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellParity
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

private theorem expected_blocks :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℂ) (tau : ℂ),
    q1PairedCellParityPencil N a tau = Matrix.fromBlocks
      ((1+tau/3) • q1CoarseEndpointDiagonal N a)
      ((-(1-tau/6)) • q1CoarseCellCoupling N a)
      ((-(1-tau/6)) • (q1CoarseCellCoupling N a)ᵀ)
      ((2*(1+tau/3)) • q1CoarseCellDiagonal N a) := q1_paired_cell_parity_blocks

private theorem expected_real_adjoint :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ),
    (q1CoarseCellCoupling N (fun c => (a c : ℂ)))ᴴ =
      (q1CoarseCellCoupling N (fun c => (a c : ℂ)))ᵀ :=
  q1_coarse_cell_coupling_real_adjoint

private theorem expected_physical_blocks :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (tau : ℝ),
    q1PairedCellParityPencil N (fun c => (a c : ℂ)) (tau : ℂ) = Matrix.fromBlocks
      ((1+(tau : ℂ)/3) • q1CoarseEndpointDiagonal N (fun c => (a c : ℂ)))
      ((-(1-(tau : ℂ)/6)) • q1CoarseCellCoupling N (fun c => (a c : ℂ)))
      ((-(1-(tau : ℂ)/6)) • (q1CoarseCellCoupling N (fun c => (a c : ℂ)))ᴴ)
      ((2*(1+(tau : ℂ)/3)) • q1CoarseCellDiagonal N (fun c => (a c : ℂ))) :=
  q1_paired_cell_physical_blocks

private theorem expected_fine_posDef :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell tau : ℝ)
    (_hell : 0 < ell) (_htau : 0 < tau) (_ha : ∀ c, ell ≤ a c),
    (q1PairedCellParityPencil N (fun c => (a c : ℂ)) (tau : ℂ)).PosDef :=
  q1_paired_cell_physical_posDef

private theorem expected_fine_isUnit :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell tau : ℝ)
    (_hell : 0 < ell) (_htau : 0 < tau) (_ha : ∀ c, ell ≤ a c),
    IsUnit (q1PairedCellParityPencil N (fun c => (a c : ℂ)) (tau : ℂ)) :=
  q1_paired_cell_physical_isUnit

private theorem expected_diagonal_inverse :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℂ) (_ha : ∀ c, a c ≠ 0),
    (q1CoarseCellDiagonal N a)⁻¹ = Matrix.diagonal (fun c => (a c)⁻¹) :=
  q1_coarse_cell_diagonal_inverse

private theorem expected_elimination :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℂ) (_ha : ∀ c, a c ≠ 0),
    q1CoarseCellCoupling N a * (q1CoarseCellDiagonal N a)⁻¹ *
      (q1CoarseCellCoupling N a)ᵀ =
      (2 : ℂ) • q1CoarseEndpointDiagonal N a - q1WeightedCellEdge N a :=
  q1_coarse_cell_coupling_elimination

private theorem expected_coarse :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℂ) (tau : ℂ),
    (q1PairedCellParityTransfer N)ᴴ*q1PairedCellParityPencil N a tau*
      q1PairedCellParityTransfer N =
      (1/2 : ℂ) • q1WeightedCellEdge N a + (2*tau) • q1WeightedCellMass N a :=
  q1_paired_cell_parity_coarse

private theorem expected_schur :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℂ) (tau : ℂ)
    (_ha : ∀ c, a c ≠ 0) (_ht : 1+tau/3 ≠ 0),
    q1PairedCellSchur N a tau =
      (tau*(1+tau/12)/(1+tau/3)) • q1CoarseEndpointDiagonal N a +
      ((1-tau/6)^2/(2*(1+tau/3))) • q1WeightedCellEdge N a :=
  q1_paired_cell_schur_formula

private theorem expected_schur_posDef :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell tau : ℝ)
    (_hell : 0 < ell) (_htau : 0 < tau) (_ha : ∀ c, ell ≤ a c),
    (q1PairedCellSchur N (fun c => (a c : ℂ)) (tau : ℂ)).PosDef :=
  q1_paired_cell_schur_posDef

private theorem expected_schur_inverse :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell tau : ℝ)
    (_hell : 0 < ell) (_htau : 0 < tau) (_ha : ∀ c, ell ≤ a c),
    let S := q1PairedCellSchur N (fun c => (a c : ℂ)) (tau : ℂ)
    S*S⁻¹ = 1 ∧ S⁻¹*S = 1 := q1_paired_cell_schur_inverse

-- Coincident periodic neighbours contribute twice, including complex phases.
example (a : ℂ) : q1CoarseCellCoupling 1 (fun _ => a) 0 0 = 2*a := by
  norm_num [q1CoarseCellCoupling,q1Prev]
  ring

example (a tau : ℂ) :
    q1PairedCellParityPencil 1 (fun _ => a) tau (Sum.inl 0) (Sum.inr 0) =
      -2*(1-tau/6)*a := by
  rw [q1_paired_cell_parity_blocks]
  simp [q1CoarseCellCoupling,q1Prev]
  ring

-- The cancellation at tau=6 affects only the off-diagonal blocks.
example (a : Fin 2 → ℂ) :
    (q1PairedCellParityPencil 2 a 6).toBlocks₁₂ = 0 := by
  rw [q1_paired_cell_parity_blocks]
  norm_num

example : q1PairedCellParityPencil 2 ![1,3] 12 (Sum.inl 0) (Sum.inr 1) = 3 := by
  rw [q1_paired_cell_parity_blocks]
  norm_num [q1CoarseCellCoupling,q1Prev]

-- Evaluate that signed corner from the independently assembled fine matrix.
example : q1PairedCellPencil 2 ![1,3] 12 0 3 = 3 := by
  norm_num [q1PairedCellPencil,q1WeightedCellEdge,q1WeightedCellMass,
    q1CellEvaluation,q1CellLocalEdge,q1CellLocalMass,Matrix.mul_apply,
    Matrix.transpose_apply,Fin.sum_univ_succ,q1Next,q1CoarseFloor]

example (a : Fin 2 → ℂ) (ha : ∀ c, a c ≠ 0) :
    q1PairedCellSchur 2 a 6 = (3 : ℂ) • q1CoarseEndpointDiagonal 2 a := by
  rw [q1_paired_cell_schur_formula 2 a 6 ha (by norm_num)]
  norm_num

example :
    let S := q1PairedCellSchur 2 (fun c => ((![1,3] : Fin 2 → ℝ) c : ℂ)) (48 : ℝ)
    S*S⁻¹ = 1 ∧ S⁻¹*S = 1 :=
  q1_paired_cell_schur_inverse 2 ![1,3] 1 48 (by norm_num) (by norm_num)
    (by intro c; fin_cases c <;> norm_num)

#print axioms q1_paired_cell_parity_blocks
#print axioms q1_coarse_cell_coupling_real_adjoint
#print axioms q1_paired_cell_physical_blocks
#print axioms q1_paired_cell_physical_posDef
#print axioms q1_paired_cell_physical_isUnit
#print axioms q1_coarse_cell_diagonal_inverse
#print axioms q1_coarse_cell_coupling_elimination
#print axioms q1_paired_cell_parity_coarse
#print axioms q1_paired_cell_schur_formula
#print axioms q1_paired_cell_schur_posDef
#print axioms q1_paired_cell_schur_inverse
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests

import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellTransfer
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests

open Matrix
open scoped BigOperators
set_option autoImplicit false

private theorem expected_mass_galerkin :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℂ),
    (q1GridInterpolation N)ᴴ *
      q1WeightedCellMass (2*N) (fun t => a (q1CoarseFloor t)) * q1GridInterpolation N =
      (2 : ℂ) • q1WeightedCellMass N a :=
  q1_weighted_cell_mass_galerkin

private theorem expected_edge_galerkin :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℂ),
    (q1GridInterpolation N)ᴴ *
      q1WeightedCellEdge (2*N) (fun t => a (q1CoarseFloor t)) * q1GridInterpolation N =
      (1/2 : ℂ) • q1WeightedCellEdge N a :=
  q1_weighted_cell_edge_galerkin

private theorem expected_pencil_galerkin :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℂ) (τ : ℂ),
    (q1GridInterpolation N)ᴴ *
      (q1WeightedCellEdge (2*N) (fun t => a (q1CoarseFloor t)) +
        τ • q1WeightedCellMass (2*N) (fun t => a (q1CoarseFloor t))) *
      q1GridInterpolation N =
      (1/2 : ℂ) • q1WeightedCellEdge N a + (2*τ) • q1WeightedCellMass N a :=
  q1_weighted_cell_pencil_galerkin

-- The original interpolator and direct cell sums, including repeated endpoints.
example (a : Fin 1 → ℂ) :
    ((q1GridInterpolation 1)ᴴ *
      q1WeightedCellMass 2 (fun t => a (q1CoarseFloor t)) * q1GridInterpolation 1) 0 0 =
      2*a 0 := by
  rw [q1_weighted_cell_mass_galerkin]
  simp [q1WeightedCellMass, q1CellEvaluation, q1CellLocalMass, Matrix.mul_apply,
    Matrix.transpose_apply, q1Next, Fin.sum_univ_two]
  ring

example (a : Fin 1 → ℂ) :
    (q1GridInterpolation 1)ᴴ *
      q1WeightedCellEdge 2 (fun t => a (q1CoarseFloor t)) * q1GridInterpolation 1 = 0 := by
  rw [q1_weighted_cell_edge_galerkin]
  ext i j
  fin_cases i; fin_cases j
  simp [q1WeightedCellEdge, q1CellEvaluation, q1CellLocalEdge, Matrix.mul_apply,
    Matrix.transpose_apply, q1Next, Fin.sum_univ_two]

-- A same-material shifted corner, evaluated by the original fine assembly.
example :
    ((q1GridInterpolation 2)ᴴ *
      (q1WeightedCellEdge 4 (fun t => (![1,3] : Fin 2 → ℂ) (q1CoarseFloor t)) +
        (12 : ℂ) • q1WeightedCellMass 4
          (fun t => (![1,3] : Fin 2 → ℂ) (q1CoarseFloor t))) *
      q1GridInterpolation 2) 0 1 = 14 := by
  norm_num [q1GridInterpolation, q1WeightedCellMass, q1WeightedCellEdge,
    q1CellEvaluation, q1CellLocalMass, q1CellLocalEdge, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
    q1CoarseFloor, q1Next]
  norm_num [Fin.ext_iff, Fin.val_succ, map_ofNat]

-- The universal theorem consumes that same original object, without a new
-- coarse-operator or correct-Galerkin premise.
example :
    ((q1GridInterpolation 2)ᴴ *
      (q1WeightedCellEdge 4 (fun t => (![1,3] : Fin 2 → ℂ) (q1CoarseFloor t)) +
        (12 : ℂ) • q1WeightedCellMass 4
          (fun t => (![1,3] : Fin 2 → ℂ) (q1CoarseFloor t))) *
      q1GridInterpolation 2) 0 1 = 14 := by
  rw [q1_weighted_cell_pencil_galerkin]
  norm_num [q1WeightedCellMass, q1WeightedCellEdge, q1CellEvaluation,
    q1CellLocalMass, q1CellLocalEdge, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, q1Next]

#print axioms q1_weighted_cell_mass_galerkin
#print axioms q1_weighted_cell_edge_galerkin
#print axioms q1_weighted_cell_pencil_galerkin

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests

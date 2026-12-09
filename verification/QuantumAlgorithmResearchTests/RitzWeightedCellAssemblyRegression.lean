import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellAssembly
import Mathlib.Tactic.NormNum
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests

open Matrix
open scoped BigOperators

set_option autoImplicit false

private theorem expected_weighted_mass :
    ∀ {N : ℕ} [NeZero N] (a u : Fin N → ℂ) (i : Fin N),
    (q1WeightedCellMass N a *ᵥ u) i =
      (a (q1Prev i) + a i) * u i / 3 +
        a (q1Prev i) * u (q1Prev i) / 6 + a i * u (q1Next i) / 6 :=
  @q1_weighted_cell_mass_apply

private theorem expected_weighted_edge :
    ∀ {N : ℕ} [NeZero N] (a u : Fin N → ℂ) (i : Fin N),
    (q1WeightedCellEdge N a *ᵥ u) i =
      (a (q1Prev i) + a i) * u i -
        a (q1Prev i) * u (q1Prev i) - a i * u (q1Next i) :=
  @q1_weighted_cell_edge_apply

private theorem expected_original_mass :
    ∀ (N : ℕ) [NeZero N],
    q1WeightedCellMass N (fun _ => 1) = (N : ℂ) • q1GridMass N :=
  q1_weighted_cell_mass_unit

private theorem expected_original_edge :
    ∀ (N : ℕ) [NeZero N],
    (N : ℂ) • q1WeightedCellEdge N (fun _ => 1) = q1GridStiffness N :=
  q1_weighted_cell_edge_unit

private theorem expected_constant_edge :
    ∀ {N : ℕ} [NeZero N] (a : Fin N → ℂ),
    q1WeightedCellEdge N a *ᵥ (fun _ => 1) = 0 :=
  @q1_weighted_cell_edge_constant

private theorem expected_constant_mass :
    ∀ {N : ℕ} [NeZero N] (a : Fin N → ℂ) (i : Fin N),
    (q1WeightedCellMass N a *ᵥ (fun _ => 1)) i = (a (q1Prev i) + a i) / 2 :=
  @q1_weighted_cell_mass_constant

-- Direct cell-sum evaluation, not a stencil supplied as an input hypothesis.
example (a : Fin 1 → ℂ) : q1WeightedCellMass 1 a 0 0 = a 0 := by
  simp [q1WeightedCellMass, q1CellEvaluation, q1CellLocalMass, Matrix.mul_apply,
    Fin.sum_univ_two, q1Next, Matrix.transpose_apply]
  ring

example (a : Fin 1 → ℂ) : q1WeightedCellEdge 1 a 0 0 = 0 := by
  simp [q1WeightedCellEdge, q1CellEvaluation, q1CellLocalEdge, Matrix.mul_apply,
    Fin.sum_univ_two, q1Next, Matrix.transpose_apply]

-- Both periodic cells contribute to this same two-node off-diagonal.
example : q1WeightedCellMass 2 ![1, 3] 0 1 = (2/3 : ℂ) := by
  norm_num [q1WeightedCellMass, q1CellEvaluation, q1CellLocalMass, Matrix.mul_apply,
    Fin.sum_univ_two, q1Next, Matrix.transpose_apply]

example : q1WeightedCellEdge 2 ![1, 3] 0 1 = (-4 : ℂ) := by
  norm_num [q1WeightedCellEdge, q1CellEvaluation, q1CellLocalEdge, Matrix.mul_apply,
    Fin.sum_univ_two, q1Next, Matrix.transpose_apply]

-- A nonuniform three-cell weighted mass does not preserve the constant vector
-- as a scalar multiple of itself: both actual row outputs are consumed.
example : (q1WeightedCellMass 3 ![1, 3, 2] *ᵥ (fun _ => 1)) 0 = (3/2 : ℂ) := by
  rw [q1_weighted_cell_mass_constant]
  norm_num [q1Prev]

example : (q1WeightedCellMass 3 ![1, 3, 2] *ᵥ (fun _ => 1)) 1 = (2 : ℂ) := by
  rw [q1_weighted_cell_mass_constant]
  norm_num [q1Prev]

example : q1WeightedCellEdge 3 ![1, 3, 2] *ᵥ (fun _ => 1) = 0 :=
  q1_weighted_cell_edge_constant _

private theorem expected_mass_edge :
    ∀ {N : ℕ} [NeZero N] (a : Fin N → ℂ),
    q1WeightedCellMass N a =
      (1/2 : ℂ) • Matrix.diagonal (fun i => a (q1Prev i) + a i) -
        (1/6 : ℂ) • q1WeightedCellEdge N a :=
  @q1_weighted_cell_mass_edge

private theorem expected_shifted_constant :
    ∀ {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℂ) (i : Fin N),
    ((q1WeightedCellEdge N a + τ • q1WeightedCellMass N a) *ᵥ (fun _ => 1)) i =
      τ * (a (q1Prev i) + a i) / 2 :=
  @q1_weighted_cell_pencil_constant

example : ((q1WeightedCellEdge 3 ![1, 3, 2] +
    (6 : ℂ) • q1WeightedCellMass 3 ![1, 3, 2]) *ᵥ (fun _ => 1)) 0 = 9 := by
  rw [q1_weighted_cell_pencil_constant]
  norm_num [q1Prev]

#print axioms q1_weighted_cell_mass_edge
#print axioms q1_weighted_cell_pencil_constant
#print axioms q1_weighted_cell_mass_apply
#print axioms q1_weighted_cell_edge_apply
#print axioms q1_weighted_cell_mass_unit
#print axioms q1_weighted_cell_edge_unit
#print axioms q1_weighted_cell_mass_constant
#print axioms q1_weighted_cell_edge_constant

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests

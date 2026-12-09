import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellEnergy
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

private theorem expected_edge_psd :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (_ha : ∀ c, 0 ≤ a c),
    (q1WeightedCellEdge N (fun c => (a c : ℂ))).PosSemidef :=
  q1_weighted_cell_edge_posSemidef

private theorem expected_mass_psd :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (_ha : ∀ c, 0 ≤ a c),
    (q1WeightedCellMass N (fun c => (a c : ℂ))).PosSemidef :=
  q1_weighted_cell_mass_posSemidef

private theorem expected_mass_lower :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell : ℝ)
    (_hell : 0 ≤ ell) (_ha : ∀ c, ell ≤ a c),
    (q1WeightedCellMass N (fun c => (a c : ℂ)) - ((ell : ℂ)/3) • 1).PosSemidef :=
  q1_weighted_cell_mass_lower

private theorem expected_mass_posDef :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell : ℝ)
    (_hell : 0 < ell) (_ha : ∀ c, ell ≤ a c),
    (q1WeightedCellMass N (fun c => (a c : ℂ))).PosDef :=
  q1_weighted_cell_mass_posDef

private theorem expected_pencil_lower :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell tau : ℝ)
    (_hell : 0 ≤ ell) (_htau : 0 ≤ tau) (_ha : ∀ c, ell ≤ a c),
    (q1WeightedCellEdge N (fun c => (a c : ℂ)) +
      (tau : ℂ) • q1WeightedCellMass N (fun c => (a c : ℂ)) -
      ((tau : ℂ)*(ell : ℂ)/3) • 1).PosSemidef :=
  q1_weighted_cell_pencil_lower

private theorem expected_pencil_posDef :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell tau : ℝ)
    (_hell : 0 < ell) (_htau : 0 < tau) (_ha : ∀ c, ell ≤ a c),
    (q1WeightedCellEdge N (fun c => (a c : ℂ)) +
      (tau : ℂ) • q1WeightedCellMass N (fun c => (a c : ℂ))).PosDef :=
  q1_weighted_cell_pencil_posDef

private theorem expected_pencil_isUnit :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell tau : ℝ)
    (_hell : 0 < ell) (_htau : 0 < tau) (_ha : ∀ c, ell ≤ a c),
    IsUnit (q1WeightedCellEdge N (fun c => (a c : ℂ)) +
      (tau : ℂ) • q1WeightedCellMass N (fun c => (a c : ℂ))) :=
  q1_weighted_cell_pencil_isUnit

private theorem expected_inverse :
    ∀ (N : ℕ) [NeZero N] (a : Fin N → ℝ) (ell tau : ℝ)
    (_hell : 0 < ell) (_htau : 0 < tau) (_ha : ∀ c, ell ≤ a c),
    let A := q1WeightedCellEdge N (fun c => (a c : ℂ)) +
      (tau : ℂ) • q1WeightedCellMass N (fun c => (a c : ℂ))
    A*A⁻¹ = 1 ∧ A⁻¹*A = 1 := q1_weighted_cell_pencil_inverse

-- The literal constant input survives even when the longitudinal space is one
-- node and its stiffness is identically zero.
example : ((q1WeightedCellEdge 1 (fun _ => 1) +
    (2 : ℂ) • q1WeightedCellMass 1 (fun _ => 1)) *ᵥ (fun _ => 1)) 0 = 2 := by
  rw [q1_weighted_cell_pencil_constant]
  norm_num

example : (q1WeightedCellEdge 1 (fun _ => 1) +
    (2 : ℂ) • q1WeightedCellMass 1 (fun _ => 1)).PosDef :=
  q1_weighted_cell_pencil_posDef 1 (fun _ => 1) 1 2 (by norm_num) (by norm_num) (by simp)

-- Zero shift cannot reuse the ordinary inverse premise, already at N=1.
example : ¬IsUnit (q1WeightedCellEdge 1 (fun _ => 1)) := by
  have hz : q1WeightedCellEdge 1 (fun _ => 1) = 0 := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [q1WeightedCellEdge,q1CellEvaluation,q1CellLocalEdge,
      Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,q1Next]
  rw [hz]
  exact not_isUnit_zero

example : (q1WeightedCellMass 3 (fun c => ((![1,3,2] : Fin 3 → ℝ) c : ℂ)) -
    (1/3 : ℂ) • 1).PosSemidef :=
  q1_weighted_cell_mass_lower 3 ![1,3,2] 1 (by norm_num) (by intro c; fin_cases c <;> norm_num)

example :
    let A := q1WeightedCellEdge 3 (fun c => ((![1,3,2] : Fin 3 → ℝ) c : ℂ)) +
      ((1/2 : ℝ) : ℂ) • q1WeightedCellMass 3 (fun c => ((![1,3,2] : Fin 3 → ℝ) c : ℂ))
    A*A⁻¹ = 1 ∧ A⁻¹*A = 1 :=
  q1_weighted_cell_pencil_inverse 3 ![1,3,2] 1 (1/2) (by norm_num) (by norm_num)
    (by intro c; fin_cases c <;> norm_num)

#print axioms q1_weighted_cell_edge_posSemidef
#print axioms q1_weighted_cell_mass_posSemidef
#print axioms q1_weighted_cell_mass_lower
#print axioms q1_weighted_cell_mass_posDef
#print axioms q1_weighted_cell_pencil_lower
#print axioms q1_weighted_cell_pencil_posDef
#print axioms q1_weighted_cell_pencil_isUnit
#print axioms q1_weighted_cell_pencil_inverse
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests

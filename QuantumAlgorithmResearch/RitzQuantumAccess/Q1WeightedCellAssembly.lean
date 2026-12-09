import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicStencil
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
/-!
# Weighted periodic Q1 operators from actual cell sums

Each cell evaluates its two endpoint values and contributes the integrated
reference mass or edge Gram. Contributions are added even when periodic
endpoints coincide. The unit-material specialization connects this independent
assembly to the existing original stencil; no Fourier identity is assumed.
All matrices here are dimensionless: raw mass is `M / N`, raw stiffness is `N L`.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped BigOperators

/-- The two original nodal evaluations on a physical periodic cell. -/
def q1CellEvaluation {N : ℕ} [NeZero N] (c : Fin N) :
    Matrix (Fin 2) (Fin N) ℂ := fun e i =>
  if i = (if e = 0 then c else q1Next c) then 1 else 0

/-- Integrated reference-interval consistent mass. -/
noncomputable def q1CellLocalMass : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1/3, 1/6; 1/6, 1/3]

/-- Integrated reference-interval derivative Gram. -/
def q1CellLocalEdge : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, -1; -1, 1]

/-- Dimensionless weighted consistent mass, assembled cell by cell. -/
noncomputable def q1WeightedCellMass (N : ℕ) [NeZero N] (a : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ c, a c • ((q1CellEvaluation c)ᵀ * q1CellLocalMass * q1CellEvaluation c)

/-- Dimensionless weighted stiffness, assembled cell by cell. -/
noncomputable def q1WeightedCellEdge (N : ℕ) [NeZero N] (a : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ c, a c • ((q1CellEvaluation c)ᵀ * q1CellLocalEdge * q1CellEvaluation c)

private theorem cell_mass_action {N : ℕ} [NeZero N] (c i : Fin N) (u : Fin N → ℂ) :
    (((q1CellEvaluation c)ᵀ * q1CellLocalMass * q1CellEvaluation c) *ᵥ u) i =
      (if i = c then u c / 3 + u (q1Next c) / 6 else 0) +
      (if i = q1Next c then u c / 6 + u (q1Next c) / 3 else 0) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    q1CellEvaluation, q1CellLocalMass, Matrix.transpose_apply, ite_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs <;> ring

private theorem cell_edge_action {N : ℕ} [NeZero N] (c i : Fin N) (u : Fin N → ℂ) :
    (((q1CellEvaluation c)ᵀ * q1CellLocalEdge * q1CellEvaluation c) *ᵥ u) i =
      (if i = c then u c - u (q1Next c) else 0) +
      (if i = q1Next c then u (q1Next c) - u c else 0) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    q1CellEvaluation, q1CellLocalEdge, Matrix.transpose_apply, ite_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs <;> ring

private theorem next_rotate {N : ℕ} [NeZero N] (c : Fin N) :
    q1Next c = finRotate N c := by
  rw [finRotate_apply]
  apply Fin.ext
  simp [q1Next, Fin.val_add, Nat.add_mod]

private theorem prev_rotate {N : ℕ} [NeZero N] (c : Fin N) :
    q1Prev c = (finRotate N).symm c := by
  rw [finRotate_symm_apply]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    apply Fin.ext
    simp only [q1Prev, Fin.val_sub, Fin.val_one]
    congr 1
    omega

private theorem eq_next_iff {N : ℕ} [NeZero N] (i c : Fin N) :
    i = q1Next c ↔ c = q1Prev i := by
  rw [next_rotate, prev_rotate]
  constructor
  · intro h
    exact ((finRotate N).symm_apply_apply c).symm.trans (congrArg (finRotate N).symm h.symm)
  · intro h
    rw [h, Equiv.apply_symm_apply]

private theorem next_prev {N : ℕ} [NeZero N] (i : Fin N) :
    q1Next (q1Prev i) = i := by
  rw [next_rotate, prev_rotate, Equiv.apply_symm_apply]

/-- Reusable cyclic-neighbour cancellation for consumers of actual cell indices. -/
theorem q1_next_prev {N : ℕ} [NeZero N] (i : Fin N) : q1Next (q1Prev i) = i :=
  next_prev i

/-- The reverse cyclic-neighbour cancellation on the same original indices. -/
theorem q1_prev_next {N : ℕ} [NeZero N] (i : Fin N) : q1Prev (q1Next i) = i := by
  rw [prev_rotate,next_rotate,Equiv.symm_apply_apply]

/-- Exact predecessor test; no distinct-neighbour premise is needed. -/
theorem q1_next_iff_prev {N : ℕ} [NeZero N] (i c : Fin N) :
    i = q1Next c ↔ c = q1Prev i := eq_next_iff i c

/-- Weighted consistent-mass stencil, derived from independent local cell Grams.
Both neighboring contributions remain present at N=1 and N=2. -/
theorem q1_weighted_cell_mass_apply {N : ℕ} [NeZero N]
    (a u : Fin N → ℂ) (i : Fin N) :
    (q1WeightedCellMass N a *ᵥ u) i =
      (a (q1Prev i) + a i) * u i / 3 +
        a (q1Prev i) * u (q1Prev i) / 6 + a i * u (q1Next i) / 6 := by
  classical
  simp only [q1WeightedCellMass, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cell_mass_action]
  simp_rw [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, eq_next_iff]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, next_prev]
  ring

/-- Weighted stiffness stencil from the same original cell evaluation maps. -/
theorem q1_weighted_cell_edge_apply {N : ℕ} [NeZero N]
    (a u : Fin N → ℂ) (i : Fin N) :
    (q1WeightedCellEdge N a *ᵥ u) i =
      (a (q1Prev i) + a i) * u i -
        a (q1Prev i) * u (q1Prev i) - a i * u (q1Next i) := by
  classical
  simp only [q1WeightedCellEdge, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cell_edge_action]
  simp_rw [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, eq_next_iff]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, next_prev]
  ring

/-- Unit-material cell mass is the original raw mass times the node count. -/
theorem q1_weighted_cell_mass_unit (N : ℕ) [NeZero N] :
    q1WeightedCellMass N (fun _ => 1) = (N : ℂ) • q1GridMass N := by
  apply Matrix.mulVec_injective
  funext u i
  simp only [q1_weighted_cell_mass_apply, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, q1_grid_mass_apply]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp [hn]
  ring

/-- Unit-material cell stiffness has the existing raw stiffness scale. -/
theorem q1_weighted_cell_edge_unit (N : ℕ) [NeZero N] :
    (N : ℂ) • q1WeightedCellEdge N (fun _ => 1) = q1GridStiffness N := by
  apply Matrix.mulVec_injective
  funext u i
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    q1_weighted_cell_edge_apply, q1_grid_stiffness_apply]
  ring

/-- Constants are killed by the assembled stiffness for every material. -/
theorem q1_weighted_cell_edge_constant {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    q1WeightedCellEdge N a *ᵥ (fun _ => 1) = 0 := by
  funext i
  rw [q1_weighted_cell_edge_apply]
  simp

/-- The weighted mass action on constants, which need not be a constant vector. -/
theorem q1_weighted_cell_mass_constant {N : ℕ} [NeZero N]
    (a : Fin N → ℂ) (i : Fin N) :
    (q1WeightedCellMass N a *ᵥ (fun _ => 1)) i = (a (q1Prev i) + a i) / 2 := by
  rw [q1_weighted_cell_mass_apply]
  ring

/-- The same cell mass and edge form obey the endpoint-diagonal identity.
This is the weighted coarse identity used in material-direction elimination. -/
theorem q1_weighted_cell_mass_edge {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    q1WeightedCellMass N a =
      (1/2 : ℂ) • Matrix.diagonal (fun i => a (q1Prev i) + a i) -
        (1/6 : ℂ) • q1WeightedCellEdge N a := by
  apply Matrix.mulVec_injective
  funext u i
  simp only [q1_weighted_cell_mass_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
    q1_weighted_cell_edge_apply]
  ring

/-- A shifted pencil retains the actual weighted mass on the constant input.
For positive physical material and shift this column cannot be replaced by zero. -/
theorem q1_weighted_cell_pencil_constant {N : ℕ} [NeZero N]
    (a : Fin N → ℂ) (τ : ℂ) (i : Fin N) :
    ((q1WeightedCellEdge N a + τ • q1WeightedCellMass N a) *ᵥ (fun _ => 1)) i =
      τ * (a (q1Prev i) + a i) / 2 := by
  rw [Matrix.add_mulVec, q1_weighted_cell_edge_constant, Matrix.smul_mulVec]
  simp only [zero_add, Pi.smul_apply, smul_eq_mul]
  rw [q1_weighted_cell_mass_constant]
  ring

end QuantumAlgorithmResearch.RitzQuantumAccess

import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellAssembly
/-!
# Same-material periodic Q1 Galerkin from the actual child cells

Fine-cell values are the parent's actual material, read through q1CoarseFloor.
The proof transports original cell evaluations through q1GridInterpolation,
then reindexes the complete cell sum. It does not assume a Galerkin identity,
Fourier formula, inverse oracle or distinct periodic endpoints.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped BigOperators

/-- Each coarse cell has two physical children, with index `2*c+e`. -/
def q1CellChildEquiv (N : ℕ) : (Fin N × Fin 2) ≃ Fin (2*N) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm N 2))

private theorem child_val (N : ℕ) (c : Fin N) (e : Fin 2) :
    (q1CellChildEquiv N (c,e)).val = 2*c.val+e.val := by
  simp [q1CellChildEquiv, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private theorem child_floor (N : ℕ) (c : Fin N) (e : Fin 2) :
    q1CoarseFloor (q1CellChildEquiv N (c,e)) = c := by
  apply Fin.ext
  change (q1CellChildEquiv N (c,e)).val / 2 = c.val
  rw [child_val]
  omega

private theorem next_child_even (N : ℕ) [NeZero N] (c : Fin N) :
    q1Next (q1CellChildEquiv N (c,0)) = q1CellChildEquiv N (c,1) := by
  apply Fin.ext
  change ((q1CellChildEquiv N (c,0)).val+1) % (2*N) = _
  simp only [child_val, Fin.val_zero, Fin.val_one, add_zero]
  rw [Nat.mod_eq_of_lt]
  omega

private theorem next_child_odd (N : ℕ) [NeZero N] (c : Fin N) :
    q1Next (q1CellChildEquiv N (c,1)) = q1CellChildEquiv N (q1Next c,0) := by
  apply Fin.ext
  change ((q1CellChildEquiv N (c,1)).val+1) % (2*N) = _
  simp only [child_val, Fin.val_zero, Fin.val_one, add_zero]
  change (2*c.val+1+1) % (2*N) = 2*((c.val+1)%N)
  rw [show 2*c.val+1+1 = 2*(c.val+1) by omega, Nat.mul_mod_mul_left]

/-- The original parent of either actual child cell. -/
theorem q1_cell_child_coarse_floor (N : ℕ) (c : Fin N) (e : Fin 2) :
    q1CoarseFloor (q1CellChildEquiv N (c,e)) = c := child_floor N c e

/-- Successor from the first child to the second, with actual periodic labels. -/
theorem q1_cell_child_next_even (N : ℕ) [NeZero N] (c : Fin N) :
    q1Next (q1CellChildEquiv N (c,0)) = q1CellChildEquiv N (c,1) := next_child_even N c

/-- Successor across the parent boundary, including wrap and N=1. -/
theorem q1_cell_child_next_odd (N : ℕ) [NeZero N] (c : Fin N) :
    q1Next (q1CellChildEquiv N (c,1)) = q1CellChildEquiv N (q1Next c,0) := next_child_odd N c

private theorem interpolate_child (N : ℕ) [NeZero N] (c : Fin N) (e : Fin 2)
    (u : Fin N → ℂ) :
    (q1GridInterpolation N *ᵥ u) (q1CellChildEquiv N (c,e)) =
      if e = 0 then u c else (u c+u (q1Next c))/2 := by
  rw [q1_grid_interpolation_apply, child_floor]
  have hp : (q1CellChildEquiv N (c,e)).val % 2 = e.val := by
    rw [child_val]
    omega
  rw [hp]
  fin_cases e <;> simp

private noncomputable def childLeft : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;1/2,1/2]
private noncomputable def childRight : Matrix (Fin 2) (Fin 2) ℂ := !![1/2,1/2;0,1]

private theorem evaluation_action {N : ℕ} [NeZero N] (c : Fin N) (u : Fin N → ℂ)
    (e : Fin 2) :
    (q1CellEvaluation c *ᵥ u) e = if e = 0 then u c else u (q1Next c) := by
  simp only [q1CellEvaluation, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> rfl

private theorem left_action (v : Fin 2 → ℂ) (e : Fin 2) :
    (childLeft *ᵥ v) e = if e = 0 then v 0 else (v 0+v 1)/2 := by
  fin_cases e <;> simp [childLeft, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals ring

private theorem right_action (v : Fin 2 → ℂ) (e : Fin 2) :
    (childRight *ᵥ v) e = if e = 0 then (v 0+v 1)/2 else v 1 := by
  fin_cases e <;> simp [childRight, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals ring

-- These local matrix transports must be proved from actual child indices,
-- then summed with the same material a(c), before invoking a Schur identity.
private theorem cell_left_transport (N : ℕ) [NeZero N] (c : Fin N) :
    q1CellEvaluation (q1CellChildEquiv N (c,0)) * q1GridInterpolation N =
      childLeft * q1CellEvaluation c := by
  apply Matrix.mulVec_injective
  funext u e
  rw [←Matrix.mulVec_mulVec, ←Matrix.mulVec_mulVec]
  rw [evaluation_action, left_action]
  fin_cases e <;> simp only [Fin.zero_eta, Fin.isValue, ite_true, one_ne_zero,
    ite_false, next_child_even, interpolate_child, evaluation_action]

private theorem cell_right_transport (N : ℕ) [NeZero N] (c : Fin N) :
    q1CellEvaluation (q1CellChildEquiv N (c,1)) * q1GridInterpolation N =
      childRight * q1CellEvaluation c := by
  apply Matrix.mulVec_injective
  funext u e
  rw [←Matrix.mulVec_mulVec, ←Matrix.mulVec_mulVec]
  rw [evaluation_action, right_action]
  fin_cases e <;> simp only [Fin.zero_eta, Fin.isValue, ite_true, one_ne_zero,
    ite_false, next_child_odd, interpolate_child, evaluation_action]

private theorem local_mass_refinement :
    childLeftᵀ*q1CellLocalMass*childLeft + childRightᵀ*q1CellLocalMass*childRight =
      (2:ℂ) • q1CellLocalMass := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [childLeft,childRight,q1CellLocalMass,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_two]

private theorem local_edge_refinement :
    childLeftᵀ*q1CellLocalEdge*childLeft + childRightᵀ*q1CellLocalEdge*childRight =
      (1/2:ℂ) • q1CellLocalEdge := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [childLeft,childRight,q1CellLocalEdge,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_two]

private theorem paired_form_refinement (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    (q1GridInterpolation N)ᵀ *
      (∑ t : Fin (2*N), a (q1CoarseFloor t) •
        ((q1CellEvaluation t)ᵀ*m*q1CellEvaluation t)) * q1GridInterpolation N =
      ∑ c : Fin N, a c • ((q1CellEvaluation c)ᵀ *
        (childLeftᵀ*m*childLeft + childRightᵀ*m*childRight) * q1CellEvaluation c) := by
  calc
    _ = ∑ t : Fin (2*N), a (q1CoarseFloor t) •
        ((q1CellEvaluation t*q1GridInterpolation N)ᵀ*m*
          (q1CellEvaluation t*q1GridInterpolation N)) := by
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.transpose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [←(q1CellChildEquiv N).sum_comp]
      simp only [Fintype.sum_prod_type,Fin.sum_univ_two,child_floor]
      apply Finset.sum_congr rfl
      intro c hc
      rw [cell_left_transport,cell_right_transport]
      simp only [Matrix.transpose_mul,Matrix.mul_add,Matrix.add_mul,smul_add,
        Matrix.mul_assoc]

private theorem paired_mass (N : ℕ) [NeZero N] (a : Fin N → ℂ) :
    (q1GridInterpolation N)ᵀ *
      q1WeightedCellMass (2*N) (fun t => a (q1CoarseFloor t)) * q1GridInterpolation N =
      (2:ℂ) • q1WeightedCellMass N a := by
  unfold q1WeightedCellMass
  rw [paired_form_refinement,local_mass_refinement]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,smul_smul,mul_comm]

private theorem paired_edge (N : ℕ) [NeZero N] (a : Fin N → ℂ) :
    (q1GridInterpolation N)ᵀ *
      q1WeightedCellEdge (2*N) (fun t => a (q1CoarseFloor t)) * q1GridInterpolation N =
      (1/2:ℂ) • q1WeightedCellEdge N a := by
  unfold q1WeightedCellEdge
  rw [paired_form_refinement,local_edge_refinement]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,smul_smul,mul_comm]

private theorem interpolation_adjoint (N : ℕ) :
    (q1GridInterpolation N)ᴴ = (q1GridInterpolation N)ᵀ := by
  ext i j
  simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,q1GridInterpolation]
  split_ifs <;> simp

/-- Actual consistent mass Galerkin for the same material on each parent and
both children. Dimensionless mass gains two from the changed cell width. -/
theorem q1_weighted_cell_mass_galerkin (N : ℕ) [NeZero N] (a : Fin N → ℂ) :
    (q1GridInterpolation N)ᴴ *
      q1WeightedCellMass (2*N) (fun t => a (q1CoarseFloor t)) * q1GridInterpolation N =
      (2 : ℂ) • q1WeightedCellMass N a := by
  rw [interpolation_adjoint]
  exact paired_mass N a

/-- Actual edge Galerkin with the same physical material. Dimensionless edge
energy gains one half from the changed cell width. -/
theorem q1_weighted_cell_edge_galerkin (N : ℕ) [NeZero N] (a : Fin N → ℂ) :
    (q1GridInterpolation N)ᴴ *
      q1WeightedCellEdge (2*N) (fun t => a (q1CoarseFloor t)) * q1GridInterpolation N =
      (1/2 : ℂ) • q1WeightedCellEdge N a := by
  rw [interpolation_adjoint]
  exact paired_edge N a

/-- The original shifted coarse pencil comes from actual fine-cell assembly
and geometric interpolation, with the same material and consistent mass. -/
theorem q1_weighted_cell_pencil_galerkin (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (τ : ℂ) :
    (q1GridInterpolation N)ᴴ *
      (q1WeightedCellEdge (2*N) (fun t => a (q1CoarseFloor t)) +
        τ • q1WeightedCellMass (2*N) (fun t => a (q1CoarseFloor t))) *
      q1GridInterpolation N =
      (1/2 : ℂ) • q1WeightedCellEdge N a + (2*τ) • q1WeightedCellMass N a := by
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    q1_weighted_cell_mass_galerkin,q1_weighted_cell_edge_galerkin,smul_smul,mul_comm]

end QuantumAlgorithmResearch.RitzQuantumAccess

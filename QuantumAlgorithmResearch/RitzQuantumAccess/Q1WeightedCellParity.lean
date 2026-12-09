import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellTransfer
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellEnergy
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Tactic.Positivity
/-!
# Original paired-cell pencil in actual even/odd coordinates

The target is the independently assembled fine pencil reindexed by an explicit
bijection. Its four blocks are proved from the weighted cell stencils, not
assumed as the input model. Periodic repeated neighbours remain separate terms.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped BigOperators ComplexOrder

/-- Even nodes, then odd nodes, represented on the canonical block sum type. -/
def q1CellParityEquiv (N : ℕ) : (Fin N ⊕ Fin N) ≃ Fin (2*N) where
  toFun := Sum.elim (fun c => q1CellChildEquiv N (c,0)) (fun c => q1CellChildEquiv N (c,1))
  invFun t := let z := (q1CellChildEquiv N).symm t
    if z.2 = 0 then Sum.inl z.1 else Sum.inr z.1
  left_inv := by intro c; cases c <;> simp
  right_inv := by
    intro t
    obtain ⟨⟨c,e⟩,rfl⟩ := (q1CellChildEquiv N).surjective t
    fin_cases e <;> simp

/-- Original fine pencil, before parity reindexing. Both child values equal
that of their physical parent cell. -/
noncomputable def q1PairedCellPencil (N : ℕ) [NeZero N] (a : Fin N → ℂ) (tau : ℂ) :
    Matrix (Fin (2*N)) (Fin (2*N)) ℂ :=
  q1WeightedCellEdge (2*N) (fun t => a (q1CoarseFloor t)) +
    tau • q1WeightedCellMass (2*N) (fun t => a (q1CoarseFloor t))

/-- Actual parity coordinates of the original fine matrix. -/
noncomputable def q1PairedCellParityPencil (N : ℕ) [NeZero N] (a : Fin N → ℂ) (tau : ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  (q1PairedCellPencil N a tau).submatrix (q1CellParityEquiv N) (q1CellParityEquiv N)

/-- Coarse cell values and endpoint sums, with every periodic contribution. -/
noncomputable def q1CoarseCellDiagonal (N : ℕ) (a : Fin N → ℂ) := Matrix.diagonal a

noncomputable def q1CoarseEndpointDiagonal (N : ℕ) [NeZero N] (a : Fin N → ℂ) :=
  Matrix.diagonal (fun c => a (q1Prev c)+a c)

/-- The actual even-to-odd weighted coupling; repeated neighbours add. -/
noncomputable def q1CoarseCellCoupling (N : ℕ) [NeZero N] (a : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ := fun c d =>
  (if d = q1Prev c then a (q1Prev c) else 0)+(if d = c then a c else 0)

private theorem prev_child_even (N : ℕ) [NeZero N] (c : Fin N) :
    q1Prev (q1CellChildEquiv N (c,0)) = q1CellChildEquiv N (q1Prev c,1) := by
  symm
  apply (q1_next_iff_prev _ _).mp
  rw [q1_cell_child_next_odd,q1_next_prev]

private theorem prev_child_odd (N : ℕ) [NeZero N] (c : Fin N) :
    q1Prev (q1CellChildEquiv N (c,1)) = q1CellChildEquiv N (c,0) := by
  symm
  apply (q1_next_iff_prev _ _).mp
  rw [q1_cell_child_next_even]

private theorem source_even (N : ℕ) (v : (Fin N ⊕ Fin N) → ℂ) (c : Fin N) :
    (v ∘ (q1CellParityEquiv N).symm) (q1CellChildEquiv N (c,0)) = v (Sum.inl c) := by
  change v ((q1CellParityEquiv N).symm ((q1CellParityEquiv N) (Sum.inl c))) = _
  rw [Equiv.symm_apply_apply]

private theorem source_odd (N : ℕ) (v : (Fin N ⊕ Fin N) → ℂ) (c : Fin N) :
    (v ∘ (q1CellParityEquiv N).symm) (q1CellChildEquiv N (c,1)) = v (Sum.inr c) := by
  change v ((q1CellParityEquiv N).symm ((q1CellParityEquiv N) (Sum.inr c))) = _
  rw [Equiv.symm_apply_apply]

private theorem coupling_action (N : ℕ) [NeZero N] (a v : Fin N → ℂ) (c : Fin N) :
    (q1CoarseCellCoupling N a *ᵥ v) c = a (q1Prev c)*v (q1Prev c)+a c*v c := by
  simp [q1CoarseCellCoupling,Matrix.mulVec,dotProduct,add_mul,ite_mul,Finset.sum_add_distrib]

private theorem coupling_transpose_action (N : ℕ) [NeZero N] (a v : Fin N → ℂ) (c : Fin N) :
    ((q1CoarseCellCoupling N a)ᵀ *ᵥ v) c = a c*(v c+v (q1Next c)) := by
  have he (d : Fin N) : c = q1Prev d ↔ d = q1Next c := (q1_next_iff_prev d c).symm
  simp [q1CoarseCellCoupling,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
    add_mul,ite_mul,Finset.sum_add_distrib,he,q1_prev_next]
  ring

private theorem fine_even_action (N : ℕ) [NeZero N] (a : Fin N → ℂ) (tau : ℂ)
    (v : (Fin N ⊕ Fin N) → ℂ) (c : Fin N) :
    ((q1PairedCellPencil N a tau) *ᵥ (v ∘ (q1CellParityEquiv N).symm))
      (q1CellChildEquiv N (c,0)) =
      (1+tau/3)*(a (q1Prev c)+a c)*v (Sum.inl c) -
        (1-tau/6)*(a (q1Prev c)*v (Sum.inr (q1Prev c))+a c*v (Sum.inr c)) := by
  simp only [q1PairedCellPencil,Matrix.add_mulVec,Matrix.smul_mulVec,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,q1_weighted_cell_edge_apply,
    q1_weighted_cell_mass_apply,prev_child_even,q1_cell_child_next_even,
    q1_cell_child_coarse_floor,source_even,source_odd]
  ring

private theorem fine_odd_action (N : ℕ) [NeZero N] (a : Fin N → ℂ) (tau : ℂ)
    (v : (Fin N ⊕ Fin N) → ℂ) (c : Fin N) :
    ((q1PairedCellPencil N a tau) *ᵥ (v ∘ (q1CellParityEquiv N).symm))
      (q1CellChildEquiv N (c,1)) =
      2*(1+tau/3)*a c*v (Sum.inr c) -
        (1-tau/6)*a c*(v (Sum.inl c)+v (Sum.inl (q1Next c))) := by
  simp only [q1PairedCellPencil,Matrix.add_mulVec,Matrix.smul_mulVec,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,q1_weighted_cell_edge_apply,
    q1_weighted_cell_mass_apply,prev_child_odd,q1_cell_child_next_odd,
    q1_cell_child_coarse_floor,source_even,source_odd]
  ring

private theorem parity_even (N : ℕ) (c : Fin N) :
    q1CellParityEquiv N (Sum.inl c) = q1CellChildEquiv N (c,0) := rfl

private theorem parity_odd (N : ℕ) (c : Fin N) :
    q1CellParityEquiv N (Sum.inr c) = q1CellChildEquiv N (c,1) := rfl

/-- All four blocks of the original fine pencil, including coincident
neighbours. Over arbitrary complex material the lower block uses transpose. -/
theorem q1_paired_cell_parity_blocks (N : ℕ) [NeZero N] (a : Fin N → ℂ) (tau : ℂ) :
    q1PairedCellParityPencil N a tau = Matrix.fromBlocks
      ((1+tau/3) • q1CoarseEndpointDiagonal N a)
      ((-(1-tau/6)) • q1CoarseCellCoupling N a)
      ((-(1-tau/6)) • (q1CoarseCellCoupling N a)ᵀ)
      ((2*(1+tau/3)) • q1CoarseCellDiagonal N a) := by
  apply Matrix.mulVec_injective
  funext v s
  rw [q1PairedCellParityPencil,Matrix.submatrix_mulVec_equiv,Matrix.fromBlocks_mulVec]
  cases s with
  | inl c =>
    simp only [Function.comp_apply,Sum.elim_inl,parity_even]
    rw [fine_even_action]
    simp only [q1CoarseEndpointDiagonal,Matrix.smul_mulVec,Matrix.mulVec_diagonal,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,coupling_action,Function.comp_apply]
    ring
  | inr c =>
    simp only [Function.comp_apply,Sum.elim_inr,parity_odd]
    rw [fine_odd_action]
    simp only [q1CoarseCellDiagonal,Matrix.smul_mulVec,Matrix.mulVec_diagonal,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,coupling_transpose_action,Function.comp_apply]
    ring

/-- Physical real cell values make the actual coupling's adjoint its transpose.
No complex-phase oracle or unproved Hermitian promise is used. -/
theorem q1_coarse_cell_coupling_real_adjoint (N : ℕ) [NeZero N] (a : Fin N → ℝ) :
    (q1CoarseCellCoupling N (fun c => (a c : ℂ)))ᴴ =
      (q1CoarseCellCoupling N (fun c => (a c : ℂ)))ᵀ := by
  ext c d
  simp [q1CoarseCellCoupling,Matrix.conjTranspose_apply,Matrix.transpose_apply]
  split_ifs <;> simp

/-- The physical F_tau block identity, with the original weighted mass and
actual conjugate transpose in the lower coupling. -/
theorem q1_paired_cell_physical_blocks (N : ℕ) [NeZero N] (a : Fin N → ℝ) (tau : ℝ) :
    q1PairedCellParityPencil N (fun c => (a c : ℂ)) (tau : ℂ) = Matrix.fromBlocks
      ((1+(tau : ℂ)/3) • q1CoarseEndpointDiagonal N (fun c => (a c : ℂ)))
      ((-(1-(tau : ℂ)/6)) • q1CoarseCellCoupling N (fun c => (a c : ℂ)))
      ((-(1-(tau : ℂ)/6)) • (q1CoarseCellCoupling N (fun c => (a c : ℂ)))ᴴ)
      ((2*(1+(tau : ℂ)/3)) • q1CoarseCellDiagonal N (fun c => (a c : ℂ))) := by
  rw [q1_paired_cell_parity_blocks,q1_coarse_cell_coupling_real_adjoint]

/-- Reindexing the actual positive fine pencil preserves full-space positivity.
This is derived from physical material/shift inequalities, not a block promise. -/
theorem q1_paired_cell_physical_posDef (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell tau : ℝ) (hell : 0 < ell) (htau : 0 < tau) (ha : ∀ c, ell ≤ a c) :
    (q1PairedCellParityPencil N (fun c => (a c : ℂ)) (tau : ℂ)).PosDef := by
  have h := q1_weighted_cell_pencil_posDef (2*N) (fun t => a (q1CoarseFloor t))
    ell tau hell htau (fun t => ha (q1CoarseFloor t))
  exact h.submatrix (q1CellParityEquiv N).injective

/-- The original complete physical F_tau has a genuine ordinary inverse. -/
theorem q1_paired_cell_physical_isUnit (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell tau : ℝ) (hell : 0 < ell) (htau : 0 < tau) (ha : ∀ c, ell ≤ a c) :
    IsUnit (q1PairedCellParityPencil N (fun c => (a c : ℂ)) (tau : ℂ)) :=
  (q1_paired_cell_physical_posDef N a ell tau hell htau ha).isUnit

/-- The actual material diagonal inverse, constructed from its true reciprocal.
The all-cells nonzero premise avoids singular diagonal inverse conventions. -/
theorem q1_coarse_cell_diagonal_inverse (N : ℕ) [NeZero N] (a : Fin N → ℂ)
    (ha : ∀ c, a c ≠ 0) :
    (q1CoarseCellDiagonal N a)⁻¹ = Matrix.diagonal (fun c => (a c)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  by_cases h : i = j
  · subst j
    simp [q1CoarseCellDiagonal,ha]
  · simp [q1CoarseCellDiagonal,h]

/-- Elimination of the actual coarse coupling, in the stated matrix order. -/
theorem q1_coarse_cell_coupling_elimination (N : ℕ) [NeZero N] (a : Fin N → ℂ)
    (ha : ∀ c, a c ≠ 0) :
    q1CoarseCellCoupling N a * (q1CoarseCellDiagonal N a)⁻¹ *
      (q1CoarseCellCoupling N a)ᵀ =
      (2 : ℂ) • q1CoarseEndpointDiagonal N a - q1WeightedCellEdge N a := by
  have hi := q1_coarse_cell_diagonal_inverse N a ha
  apply Matrix.mulVec_injective
  funext v c
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  have hmid : (q1CoarseCellDiagonal N a)⁻¹ *ᵥ ((q1CoarseCellCoupling N a)ᵀ *ᵥ v) =
      fun d => v d+v (q1Next d) := by
    funext d
    rw [hi]
    simp only [Matrix.mulVec_diagonal,coupling_transpose_action]
    field_simp [ha d]
  rw [hmid,coupling_action]
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Pi.sub_apply,Pi.smul_apply,
    q1CoarseEndpointDiagonal,Matrix.mulVec_diagonal,smul_eq_mul,
    q1_weighted_cell_edge_apply,q1_next_prev]
  ring

/-- The original raw interpolator in the same actual parity coordinates. -/
noncomputable def q1PairedCellParityTransfer (N : ℕ) :
    Matrix (Fin N ⊕ Fin N) (Fin N) ℂ :=
  (q1GridInterpolation N).submatrix (q1CellParityEquiv N) id

/-- True original coarse pencil after the same actual parity/Galerkin map.
The mass coefficient remains 2*tau, as forced by original cell integration. -/
theorem q1_paired_cell_parity_coarse (N : ℕ) [NeZero N] (a : Fin N → ℂ) (tau : ℂ) :
    (q1PairedCellParityTransfer N)ᴴ*q1PairedCellParityPencil N a tau*
      q1PairedCellParityTransfer N =
      (1/2 : ℂ) • q1WeightedCellEdge N a + (2*tau) • q1WeightedCellMass N a := by
  simp only [q1PairedCellParityTransfer,q1PairedCellParityPencil,
    Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  exact q1_weighted_cell_pencil_galerkin N a tau

/-- Actual Schur complement extracted from the proved original parity matrix. -/
noncomputable def q1PairedCellSchur (N : ℕ) [NeZero N] (a : Fin N → ℂ) (tau : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let F := q1PairedCellParityPencil N a tau
  F.toBlocks₁₁ - F.toBlocks₁₂*(F.toBlocks₂₂)⁻¹*F.toBlocks₂₁

/-- The original Schur complement equals the weighted coarse endpoint/edge
pencil. Coefficient nonzeros and the true scalar denominator suffice. -/
theorem q1_paired_cell_schur_formula (N : ℕ) [NeZero N] (a : Fin N → ℂ) (tau : ℂ)
    (ha : ∀ c, a c ≠ 0) (ht : 1+tau/3 ≠ 0) :
    q1PairedCellSchur N a tau =
      (tau*(1+tau/12)/(1+tau/3)) • q1CoarseEndpointDiagonal N a +
      ((1-tau/6)^2/(2*(1+tau/3))) • q1WeightedCellEdge N a := by
  have hu : IsUnit (q1CoarseCellDiagonal N a) := by
    apply Matrix.isUnit_diagonal.mpr
    exact Pi.isUnit_iff.mpr (fun c => (ha c).isUnit)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hg : (2 : ℂ)*(1+tau/3) ≠ 0 := mul_ne_zero (by norm_num) ht
  letI : Invertible ((2 : ℂ)*(1+tau/3)) := invertibleOfNonzero hg
  unfold q1PairedCellSchur
  rw [q1_paired_cell_parity_blocks]
  simp only [Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,
    Matrix.inv_smul (q1CoarseCellDiagonal N a) _ hd,invOf_eq_inv,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [q1_coarse_cell_coupling_elimination N a ha]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [ht]
  ring

/-- Positive physical materials and a positive shift make the actual Schur
complement positive on the full coarse space, including constants. -/
theorem q1_paired_cell_schur_posDef (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell tau : ℝ) (hell : 0 < ell) (htau : 0 < tau) (ha : ∀ c, ell ≤ a c) :
    (q1PairedCellSchur N (fun c => (a c : ℂ)) (tau : ℂ)).PosDef := by
  have hap (c : Fin N) : 0 < a c := hell.trans_le (ha c)
  have han (c : Fin N) : (a c : ℂ) ≠ 0 := by exact_mod_cast (hap c).ne'
  have ht : (1 : ℂ)+(tau : ℂ)/3 ≠ 0 := by
    exact_mod_cast (show (1 : ℝ)+tau/3 ≠ 0 by positivity)
  rw [q1_paired_cell_schur_formula N _ _ han ht]
  have hD : (q1CoarseEndpointDiagonal N (fun c => (a c : ℂ))).PosDef := by
    apply Matrix.PosDef.diagonal
    intro c
    change (0 : ℂ) < (a (q1Prev c) : ℂ)+(a c : ℂ)
    exact_mod_cast (add_pos (hap (q1Prev c)) (hap c))
  have hs0 : (0 : ℂ) < (tau : ℂ)*(1+(tau : ℂ)/12)/(1+(tau : ℂ)/3) := by
    exact_mod_cast (show (0 : ℝ) < tau*(1+tau/12)/(1+tau/3) by positivity)
  have hs1 : (0 : ℂ) ≤ (1-(tau : ℂ)/6)^2/(2*(1+(tau : ℂ)/3)) := by
    exact_mod_cast (show (0 : ℝ) ≤ (1-tau/6)^2/(2*(1+tau/3)) by positivity)
  exact (hD.smul hs0).add_posSemidef
    ((q1_weighted_cell_edge_posSemidef N a (fun c => (hap c).le)).smul hs1)

/-- Both inverse identities of the actual extracted positive Schur complement.
The caller supplies physical inequalities, never an inverse promise. -/
theorem q1_paired_cell_schur_inverse (N : ℕ) [NeZero N] (a : Fin N → ℝ)
    (ell tau : ℝ) (hell : 0 < ell) (htau : 0 < tau) (ha : ∀ c, ell ≤ a c) :
    let S := q1PairedCellSchur N (fun c => (a c : ℂ)) (tau : ℂ)
    S*S⁻¹ = 1 ∧ S⁻¹*S = 1 := by
  let S := q1PairedCellSchur N (fun c => (a c : ℂ)) (tau : ℂ)
  have hu : IsUnit S := (q1_paired_cell_schur_posDef N a ell tau hell htau ha).isUnit
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp hu
  exact ⟨Matrix.mul_nonsing_inv S hd,Matrix.nonsing_inv_mul S hd⟩

end QuantumAlgorithmResearch.RitzQuantumAccess

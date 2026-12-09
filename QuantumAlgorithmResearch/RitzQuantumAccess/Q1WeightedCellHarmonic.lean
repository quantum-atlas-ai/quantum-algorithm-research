import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellParity
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
set_option backward.isDefEq.respectTransparency false
/-!
# Actual interpolation and harmonic extension in paired-cell coordinates

The source matrix is the original q1GridInterpolation, reindexed by q1CellParityEquiv;
its two row blocks are derived rather than assumed. Actual block elimination
proves the harmonic action and, for real physical positive inputs, the complete
ordinary inverse decomposition. No inverse oracle or correct-interpolation
promise is supplied. Native programs, complete failure banks and paid material
lookup remain separate.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

private theorem harmonic_child_val (N : ℕ) (c : Fin N) (e : Fin 2) :
    (q1CellChildEquiv N (c,e)).val = 2*c.val+e.val := by
  simp [q1CellChildEquiv, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private theorem harmonic_interpolate_child (N : ℕ) [NeZero N] (c : Fin N)
    (e : Fin 2) (v : Fin N → ℂ) :
    (q1GridInterpolation N *ᵥ v) (q1CellChildEquiv N (c,e)) =
      if e = 0 then v c else (v c+v (q1Next c))/2 := by
  rw [q1_grid_interpolation_apply,q1_cell_child_coarse_floor]
  have hp : (q1CellChildEquiv N (c,e)).val % 2 = e.val := by
    rw [harmonic_child_val]
    omega
  rw [hp]
  fin_cases e <;> simp

private theorem harmonic_coupling_transpose_action (N : ℕ) [NeZero N]
    (a v : Fin N → ℂ) (c : Fin N) :
    ((q1CoarseCellCoupling N a)ᵀ *ᵥ v) c = a c*(v c+v (q1Next c)) := by
  have he (d : Fin N) : c = q1Prev d ↔ d = q1Next c :=
    (q1_next_iff_prev d c).symm
  simp [q1CoarseCellCoupling,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
    add_mul,ite_mul,Finset.sum_add_distrib,he,q1_prev_next]
  ring

/-- The even row block of the original parity-reindexed interpolator is
the identity, including a one-cell coarse mesh. -/
theorem q1_paired_cell_transfer_even (N : ℕ) [NeZero N] :
    (q1PairedCellParityTransfer N).toRows₁ = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext c
  change (q1GridInterpolation N *ᵥ v) (q1CellChildEquiv N (c,0)) = (1 *ᵥ v) c
  rw [harmonic_interpolate_child]
  simp

/-- The odd row block of the actual interpolator is the original local
weighted coupling divided by its cell diagonal; the material cancels only
after using its true nonzero entries. Repeated periodic neighbours add. -/
theorem q1_paired_cell_transfer_odd (N : ℕ) [NeZero N] (a : Fin N → ℂ)
    (ha : ∀ c, a c ≠ 0) :
    (q1PairedCellParityTransfer N).toRows₂ =
      (1/2 : ℂ) • ((q1CoarseCellDiagonal N a)⁻¹ *
        (q1CoarseCellCoupling N a)ᵀ) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext c
  change (q1GridInterpolation N *ᵥ v) (q1CellChildEquiv N (c,1)) =
    (((1/2 : ℂ) • ((q1CoarseCellDiagonal N a)⁻¹ *
      (q1CoarseCellCoupling N a)ᵀ)) *ᵥ v) c
  rw [harmonic_interpolate_child,q1_coarse_cell_diagonal_inverse N a ha]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10,ite_false,Matrix.smul_mulVec,Pi.smul_apply,
    smul_eq_mul,← Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,
    harmonic_coupling_transpose_action]
  field_simp [ha c]

/-- The complete original interpolation, rather than a supplied block map. -/
theorem q1_paired_cell_transfer_blocks (N : ℕ) [NeZero N] (a : Fin N → ℂ)
    (ha : ∀ c, a c ≠ 0) :
    q1PairedCellParityTransfer N = Matrix.fromRows 1
      ((1/2 : ℂ) • ((q1CoarseCellDiagonal N a)⁻¹ *
        (q1CoarseCellCoupling N a)ᵀ)) := by
  calc
    q1PairedCellParityTransfer N = Matrix.fromRows
        (q1PairedCellParityTransfer N).toRows₁
        (q1PairedCellParityTransfer N).toRows₂ :=
      (Matrix.fromRows_toRows (q1PairedCellParityTransfer N)).symm
    _ = _ := by
      rw [q1_paired_cell_transfer_even,q1_paired_cell_transfer_odd N a ha]

/-- Physical materials give the adjoint form of the same actual blocks. -/
theorem q1_paired_cell_transfer_physical_blocks (N : ℕ) [NeZero N]
    (a : Fin N → ℝ) (ha : ∀ c, a c ≠ 0) :
    q1PairedCellParityTransfer N = Matrix.fromRows 1
      ((1/2 : ℂ) • ((q1CoarseCellDiagonal N (fun c => (a c : ℂ)))⁻¹ *
        (q1CoarseCellCoupling N (fun c => (a c : ℂ)))ᴴ)) := by
  rw [q1_coarse_cell_coupling_real_adjoint]
  apply q1_paired_cell_transfer_blocks
  intro c
  exact_mod_cast ha c

/-- Original odd-node injection. -/
noncomputable def q1PairedCellOddInjection (N : ℕ) :
    Matrix (Fin N ⊕ Fin N) (Fin N) ℂ := Matrix.fromRows 0 1

/-- Harmonic extension for the actual fine pencil. This is a derived
comparison map; the geometric coarse space remains the original X. -/
noncomputable def q1PairedCellHarmonic (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N) ℂ :=
  Matrix.fromRows 1
    (((1-tau/6)/(2*(1+tau/3))) •
      ((q1CoarseCellDiagonal N a)⁻¹ * (q1CoarseCellCoupling N a)ᵀ))

/-- The actual interpolation-to-harmonic correction. Its denominator 4
is forced by X-K = tau Q Z, with J=Ac^-1 B^T / 2. -/
noncomputable def q1PairedCellHarmonicCorrection (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1/(4*(1+tau/3))) •
    ((q1CoarseCellDiagonal N a)⁻¹ * (q1CoarseCellCoupling N a)ᵀ)

/-- The actual original interpolation equals harmonic extension plus the
explicit shifted odd correction. No commutation of material and inverses. -/
theorem q1_paired_cell_transfer_harmonic (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) (ha : ∀ c, a c ≠ 0)
    (ht : 1+tau/3 ≠ 0) :
    q1PairedCellParityTransfer N = q1PairedCellHarmonic N a tau +
      tau • (q1PairedCellOddInjection N * q1PairedCellHarmonicCorrection N a tau) := by
  rw [q1_paired_cell_transfer_blocks N a ha]
  unfold q1PairedCellHarmonic q1PairedCellOddInjection q1PairedCellHarmonicCorrection
  rw [Matrix.fromRows_mul]
  simp only [Matrix.zero_mul,Matrix.one_mul]
  ext i j
  cases i with
  | inl c =>
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.fromRows_apply_inl,
        smul_eq_mul,Matrix.zero_apply,mul_zero,add_zero]
  | inr c =>
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.fromRows_apply_inr,
        smul_eq_mul]
      have h3 : 3+tau ≠ 0 := by
        intro h
        apply ht
        linear_combination h / 3
      field_simp [ht,h3]
      ring


/-- The actual original coarse Gram differs from the actual Schur by the
explicit ordered coupling product. This is meaningful also at tau=0, where
it asserts equality and supplies no ordinary inverse convention. -/
theorem q1_paired_cell_coarse_schur_difference (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) (ha : ∀ c, a c ≠ 0)
    (ht : 1+tau/3 ≠ 0) :
    (q1PairedCellParityTransfer N)ᴴ * q1PairedCellParityPencil N a tau *
      q1PairedCellParityTransfer N = q1PairedCellSchur N a tau +
        (tau^2/(8*(1+tau/3))) •
          (q1CoarseCellCoupling N a * (q1CoarseCellDiagonal N a)⁻¹ *
            (q1CoarseCellCoupling N a)ᵀ) := by
  rw [q1_paired_cell_parity_coarse N a tau,
    q1_paired_cell_schur_formula N a tau ha ht,
    q1_weighted_cell_mass_edge a,
    q1_coarse_cell_coupling_elimination N a ha]
  unfold q1CoarseEndpointDiagonal
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have h3 : 3+tau ≠ 0 := by
    intro h
    apply ht
    linear_combination h / 3
  field_simp [ht,h3]
  ring

/-- The actual odd--odd principal block of the original paired pencil. -/
noncomputable def q1PairedCellOddBlock (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (q1PairedCellParityPencil N a tau).toBlocks₂₂

theorem q1_paired_cell_odd_block (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) :
    q1PairedCellOddBlock N a tau =
      (2*(1+tau/3)) • q1CoarseCellDiagonal N a := by
  simp only [q1PairedCellOddBlock,q1_paired_cell_parity_blocks,
    Matrix.toBlocks_fromBlocks₂₂]

/-- Actual odd principal block invertibility, derived entrywise from the
material and scalar denominator, including one and two cell coincidences. -/
theorem q1_paired_cell_odd_block_isUnit (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) (ha : ∀ c, a c ≠ 0)
    (ht : 1+tau/3 ≠ 0) : IsUnit (q1PairedCellOddBlock N a tau) := by
  have hg : (2 : ℂ)*(1+tau/3) ≠ 0 := mul_ne_zero (by norm_num) ht
  have he : q1PairedCellOddBlock N a tau =
      Matrix.diagonal (fun c => (2*(1+tau/3))*a c) := by
    rw [q1_paired_cell_odd_block]
    ext i j
    by_cases h : i = j
    · subst j
      simp [q1CoarseCellDiagonal]
    · simp [q1CoarseCellDiagonal,h]
  rw [he]
  apply Matrix.isUnit_diagonal.mpr
  exact Pi.isUnit_iff.mpr (fun c => (mul_ne_zero hg (ha c)).isUnit)

/-- The explicit K uses the actual block elimination coefficient. In
particular its F-harmonic interpretation is derived, not supplied. -/
theorem q1_paired_cell_harmonic_actual_blocks (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) (ha : ∀ c, a c ≠ 0)
    (ht : 1+tau/3 ≠ 0) :
    q1PairedCellHarmonic N a tau = Matrix.fromRows 1
      (-((q1PairedCellOddBlock N a tau)⁻¹ *
        (q1PairedCellParityPencil N a tau).toBlocks₂₁)) := by
  have hu : IsUnit (q1CoarseCellDiagonal N a) := by
    apply Matrix.isUnit_diagonal.mpr
    exact Pi.isUnit_iff.mpr (fun c => (ha c).isUnit)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hg : (2 : ℂ)*(1+tau/3) ≠ 0 := mul_ne_zero (by norm_num) ht
  letI : Invertible ((2 : ℂ)*(1+tau/3)) := invertibleOfNonzero hg
  have h21 : (q1PairedCellParityPencil N a tau).toBlocks₂₁ =
      (-(1-tau/6)) • (q1CoarseCellCoupling N a)ᵀ := by
    simp only [q1_paired_cell_parity_blocks,Matrix.toBlocks_fromBlocks₂₁]
  rw [q1_paired_cell_odd_block,h21,
    Matrix.inv_smul (q1CoarseCellDiagonal N a) _ hd]
  unfold q1PairedCellHarmonic
  apply congrArg (Matrix.fromRows (1 : Matrix (Fin N) (Fin N) ℂ))
  simp only [invOf_eq_inv,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  ext i j
  simp only [Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul]
  field_simp [ht]

/-- The actual F sends K to its extracted Schur on even nodes and exactly
zero on odd nodes. It follows from the actual odd inverse, without an input
harmonic-extension or Schur promise. All matrix product order is retained. -/
theorem q1_paired_cell_harmonic_action (N : ℕ) [NeZero N]
    (a : Fin N → ℂ) (tau : ℂ) (ha : ∀ c, a c ≠ 0)
    (ht : 1+tau/3 ≠ 0) :
    q1PairedCellParityPencil N a tau * q1PairedCellHarmonic N a tau =
      Matrix.fromRows (q1PairedCellSchur N a tau) 0 := by
  let F := q1PairedCellParityPencil N a tau
  let A := F.toBlocks₁₁
  let B := F.toBlocks₁₂
  let C := F.toBlocks₂₁
  let O := q1PairedCellOddBlock N a tau
  have hO := q1_paired_cell_odd_block_isUnit N a tau ha ht
  have hd := (Matrix.isUnit_iff_isUnit_det O).mp hO
  have hcancel : O * (O⁻¹ * C) = C :=
    Matrix.mul_nonsing_inv_cancel_left O C hd
  have hF : Matrix.fromBlocks A B C O = F := Matrix.fromBlocks_toBlocks F
  rw [q1_paired_cell_harmonic_actual_blocks N a tau ha ht]
  change F * Matrix.fromRows 1 (-(O⁻¹*C)) =
    Matrix.fromRows (A-B*O⁻¹*C) 0
  calc
    F * Matrix.fromRows 1 (-(O⁻¹*C)) =
        Matrix.fromBlocks A B C O * Matrix.fromRows 1 (-(O⁻¹*C)) := by rw [hF]
    _ = Matrix.fromRows (A-B*O⁻¹*C) 0 := by
      rw [Matrix.fromBlocks_mul_fromRows]
      simp only [Matrix.mul_one,Matrix.mul_neg,hcancel,add_neg_cancel,
        sub_eq_add_neg,Matrix.mul_assoc]



/-- The inverse of the original complete physical paired pencil, in terms of
its actual Schur, actual harmonic extension and actual odd principal block.
The positive shift retains the full constant channel. -/
theorem q1_paired_cell_physical_harmonic_inverse (N : ℕ) [NeZero N]
    (a : Fin N → ℝ) (ell tau : ℝ) (hell : 0 < ell) (htau : 0 < tau)
    (ha : ∀ c, ell ≤ a c) :
    (q1PairedCellParityPencil N (fun c => (a c : ℂ)) (tau : ℂ))⁻¹ =
      q1PairedCellHarmonic N (fun c => (a c : ℂ)) (tau : ℂ) *
        (q1PairedCellSchur N (fun c => (a c : ℂ)) (tau : ℂ))⁻¹ *
        (q1PairedCellHarmonic N (fun c => (a c : ℂ)) (tau : ℂ))ᴴ +
      q1PairedCellOddInjection N *
        (q1PairedCellOddBlock N (fun c => (a c : ℂ)) (tau : ℂ))⁻¹ *
        (q1PairedCellOddInjection N)ᴴ := by
  let F := q1PairedCellParityPencil N (fun c => (a c : ℂ)) (tau : ℂ)
  let A := F.toBlocks₁₁
  let B := F.toBlocks₁₂
  let C := F.toBlocks₂₁
  let O := q1PairedCellOddBlock N (fun c => (a c : ℂ)) (tau : ℂ)
  let S := q1PairedCellSchur N (fun c => (a c : ℂ)) (tau : ℂ)
  have hpF : F.PosDef := q1_paired_cell_physical_posDef N a ell tau hell htau ha
  have hpS : S.PosDef := q1_paired_cell_schur_posDef N a ell tau hell htau ha
  have hpO : O.PosDef := by
    change (F.submatrix Sum.inr Sum.inr).PosDef
    exact hpF.submatrix (by intro i j h; exact Sum.inr.inj h)
  have hC : Cᴴ = B := by
    ext i j
    change star (F (Sum.inr j) (Sum.inl i)) = F (Sum.inl i) (Sum.inr j)
    exact congrFun (congrFun hpF.isHermitian.eq (Sum.inl i)) (Sum.inr j)
  have hOi : (O⁻¹)ᴴ = O⁻¹ := hpO.isHermitian.inv.eq
  have hFull : Matrix.fromBlocks A B C O = F := Matrix.fromBlocks_toBlocks F
  letI : Invertible O := hpO.isUnit.invertible
  have hSi : IsUnit (A-B*⅟O*C) := by
    have hs : IsUnit (A-B*O⁻¹*C) := hpS.isUnit
    simpa only [Matrix.invOf_eq_nonsing_inv] using hs
  letI : Invertible (A-B*⅟O*C) := hSi.invertible
  have hFi : IsUnit (Matrix.fromBlocks A B C O) := by
    rw [hFull]
    exact hpF.isUnit
  letI : Invertible (Matrix.fromBlocks A B C O) := hFi.invertible
  have hi := Matrix.invOf_fromBlocks₂₂_eq A B C O
  simp only [Matrix.invOf_eq_nonsing_inv] at hi
  change (Matrix.fromBlocks A B C O)⁻¹ = Matrix.fromBlocks S⁻¹
    (-(S⁻¹*B*O⁻¹)) (-(O⁻¹*C*S⁻¹))
    (O⁻¹+O⁻¹*C*S⁻¹*B*O⁻¹) at hi
  rw [hFull] at hi
  have han (c : Fin N) : (a c : ℂ) ≠ 0 := by
    exact_mod_cast (hell.trans_le (ha c)).ne'
  have ht : (1 : ℂ)+(tau : ℂ)/3 ≠ 0 := by
    exact_mod_cast (show (1 : ℝ)+tau/3 ≠ 0 by positivity)
  have hK := q1_paired_cell_harmonic_actual_blocks N
    (fun c => (a c : ℂ)) (tau : ℂ) han ht
  change q1PairedCellHarmonic N (fun c => (a c : ℂ)) (tau : ℂ) =
    Matrix.fromRows 1 (-(O⁻¹*C)) at hK
  change F⁻¹ = q1PairedCellHarmonic N (fun c => (a c : ℂ)) (tau : ℂ) * S⁻¹ *
      (q1PairedCellHarmonic N (fun c => (a c : ℂ)) (tau : ℂ))ᴴ +
    q1PairedCellOddInjection N * O⁻¹ * (q1PairedCellOddInjection N)ᴴ
  rw [hi,hK]
  unfold q1PairedCellOddInjection
  simp only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_one,Matrix.conjTranspose_zero,Matrix.conjTranspose_neg,
    Matrix.conjTranspose_mul,hC,hOi,Matrix.fromRows_mul,
    Matrix.one_mul,Matrix.mul_one,
    Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_neg,Matrix.neg_mul,
    Matrix.mul_assoc,Matrix.mul_fromCols]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromRows,Matrix.fromCols,Matrix.fromBlocks,Matrix.add_apply,
      Matrix.neg_apply,add_comm]

end QuantumAlgorithmResearch.RitzQuantumAccess

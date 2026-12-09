import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LayeredCellFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1WeightedCellRitzCorrection
set_option backward.isDefEq.respectTransparency false
/-!
# Original rectangular physical fibres and paired Ritz scaling

The two matrices come from independent fine and coarse rectangular cell sums,
then the actual positive transverse Fourier transform. Only the fine matrix
is parity-reindexed. The factor one half in the coarse correction is the
changed reduced volume, not an assumed Galerkin or oracle certificate.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped ComplexOrder

/-- Literal fibre of the original positive transverse Fourier congruence. -/
noncomputable def q1LayeredCellFibre (nx ny : ℕ) [NeZero nx] [NeZero ny]
    (a : Fin nx → ℂ) (k : Fin ny) : Matrix (Fin nx) (Fin nx) ℂ :=
  ((q1LayeredTransverseFourier nx ny)ᴴ * q1LayeredCellOperator2D nx ny a *
    q1LayeredTransverseFourier nx ny).submatrix (fun i => (i,k)) (fun i => (i,k))

/-- Actual paired-material fine fibre in even/odd coordinates. -/
noncomputable def q1LayeredPairedFineFibre (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℂ) (k : Fin ny) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  (q1LayeredCellFibre (2*N) ny (fun t => a (q1CoarseFloor t)) k).submatrix
    (q1CellParityEquiv N) (q1CellParityEquiv N)

/-- Fine longitudinal inverse spacing squared times actual transverse mass. -/
noncomputable def q1LayeredPairedScale (N ny : ℕ) (k : Fin ny) : ℝ :=
  ((2*N : ℕ) : ℝ)^2 * ((2+q1PeriodicCos ny k)/3)

/-- The actual single-axis reduced transfer, parity-reindexed from the
original nodal interpolator. The scalar is the square root of the volume ratio. -/
noncomputable def q1LayeredPairedReducedTransfer (N : ℕ) :
    Matrix (Fin N ⊕ Fin N) (Fin N) ℂ :=
  ((1/(Real.sqrt 2 : ℂ)) • q1GridInterpolation N).submatrix (q1CellParityEquiv N) id

/-- Reindexing preserves the literal single-axis normalized interpolator. -/
theorem q1_layered_paired_reduced_transfer (N : ℕ) :
    q1LayeredPairedReducedTransfer N =
      (1/(Real.sqrt 2 : ℂ)) • q1PairedCellParityTransfer N := rfl

private theorem reduced_scalar_square :
    star (1/(Real.sqrt 2 : ℂ))*(1/(Real.sqrt 2 : ℂ)) = (1/2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [one_div,map_inv₀,Complex.star_def,Complex.conj_ofReal]
  rw [←mul_inv,←pow_two,hs]

/-- Both actual reduced transfer occurrences supply the volume factor half. -/
theorem q1_layered_paired_reduced_compression (N : ℕ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    q1LayeredPairedReducedTransfer N * A * (q1LayeredPairedReducedTransfer N)ᴴ =
      (1/2 : ℂ) • (q1PairedCellParityTransfer N*A*(q1PairedCellParityTransfer N)ᴴ) := by
  rw [q1_layered_paired_reduced_transfer]
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    reduced_scalar_square]

/-- Original fine/coarse fibre correction. The reduced transfer is X/sqrt2,
so its two appearances give the literal volume factor one half. -/
noncomputable def q1LayeredPairedRitzFibre (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℂ) (k : Fin ny) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  (q1LayeredPairedFineFibre N ny a k)⁻¹ -
    q1LayeredPairedReducedTransfer N * (q1LayeredCellFibre N ny a k)⁻¹ *
      (q1LayeredPairedReducedTransfer N)ᴴ

/-- The actual fine fibre retains its physical scale, mass and aspect shift. -/
theorem q1_layered_paired_fine_factor (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℂ) (k : Fin ny) :
    q1LayeredPairedFineFibre N ny a k = (q1LayeredPairedScale N ny k : ℂ) •
      q1PairedCellParityPencil N a (q1LayeredTransverseShift (2*N) ny k : ℂ) := by
  ext i j
  change _ = (q1LayeredPairedScale N ny k : ℂ) *
    (q1PairedCellPencil N a (q1LayeredTransverseShift (2*N) ny k : ℂ))
      (q1CellParityEquiv N i) (q1CellParityEquiv N j)
  rw [q1LayeredPairedFineFibre,q1LayeredCellFibre]
  simp only [Matrix.submatrix_apply,q1_layered_cell_fourier_pencil]
  simp only [q1PairedCellPencil,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    q1LayeredPairedScale]
  push_cast
  ring

/-- The independently assembled coarse fibre has scale r/2 times the actual
original compressed pencil C. The factor two is forced by cell integration. -/
theorem q1_layered_paired_coarse_factor (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℂ) (k : Fin ny) :
    q1LayeredCellFibre N ny a k = ((q1LayeredPairedScale N ny k : ℂ)/2) •
      q1PairedCellCoarseGram N a (q1LayeredTransverseShift (2*N) ny k : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hdreal : 0 < 2+q1PeriodicCos ny k := by
    have h := Real.neg_one_le_cos (q1PeriodicAngle ny k)
    change 0 < 2+Real.cos (q1PeriodicAngle ny k)
    linarith
  have hd : (2 : ℂ)+(q1PeriodicCos ny k : ℂ) ≠ 0 := by exact_mod_cast hdreal.ne'
  unfold q1PairedCellCoarseGram
  rw [q1_paired_cell_parity_coarse]
  ext i j
  simp only [q1LayeredCellFibre,Matrix.submatrix_apply,q1_layered_cell_fourier_entries,
    ite_true,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
    q1LayeredPairedScale,q1LayeredTransverseShift]
  push_cast
  field_simp [hN,hd]
  ring

/-- Every actual fine fibre scale is strictly positive, including zero label. -/
theorem q1_layered_paired_scale_pos (N ny : ℕ) [NeZero N] [NeZero ny]
    (k : Fin ny) : 0 < q1LayeredPairedScale N ny k := by
  have hm := (q1_layered_transverse_certificates (2*N) ny k).1
  have hn : (0 : ℝ) < (2*N : ℕ) := by exact_mod_cast Nat.mul_pos (by decide) (NeZero.pos N)
  unfold q1LayeredPairedScale
  exact mul_pos (sq_pos_of_pos hn) (by linarith)

/-- Nonzero physical transverse labels produce positive shifts. -/
theorem q1_layered_paired_shift_pos (N ny : ℕ) [NeZero N] [NeZero ny]
    (k : Fin ny) (hk : k ≠ 0) : 0 < q1LayeredTransverseShift (2*N) ny k := by
  have h := q1_layered_transverse_certificates (2*N) ny k
  exact lt_of_le_of_ne h.2.2.1 (Ne.symm (fun hz => hk (h.2.2.2.2.mp hz)))

/-- Ordinary physical fibre inverses and the true reduced-volume correction
are exactly the scaled actual paired correction on every nonzero fibre. No
zero-shift Green or full singular-matrix inverse is inferred. -/
theorem q1_layered_paired_ritz_factor (N ny : ℕ) [NeZero N] [NeZero ny]
    (a : Fin N → ℝ) (ell : ℝ) (hell : 0 < ell) (ha : ∀ c, ell ≤ a c)
    (k : Fin ny) (hk : k ≠ 0) :
    q1LayeredPairedRitzFibre N ny (fun c => (a c : ℂ)) k =
      ((q1LayeredPairedScale N ny k : ℂ)⁻¹) •
        q1PairedCellRitzCorrection N (fun c => (a c : ℂ))
          (q1LayeredTransverseShift (2*N) ny k : ℂ) := by
  let ac : Fin N → ℂ := fun c => (a c : ℂ)
  let tau := q1LayeredTransverseShift (2*N) ny k
  let r : ℂ := (q1LayeredPairedScale N ny k : ℂ)
  have ht : 0 < tau := q1_layered_paired_shift_pos N ny k hk
  have hr : r ≠ 0 := by
    change (q1LayeredPairedScale N ny k : ℂ) ≠ 0
    exact_mod_cast (q1_layered_paired_scale_pos N ny k).ne'
  have hr2 : r/2 ≠ 0 := div_ne_zero hr (by norm_num)
  letI : Invertible r := invertibleOfNonzero hr
  letI : Invertible (r/2) := invertibleOfNonzero hr2
  have hF := q1_paired_cell_physical_isUnit N a ell tau hell ht ha
  have hC := q1_paired_cell_coarse_gram_isUnit N a ell tau hell ht ha
  have hdF := (Matrix.isUnit_iff_isUnit_det _).mp hF
  have hdC := (Matrix.isUnit_iff_isUnit_det _).mp hC
  unfold q1LayeredPairedRitzFibre
  rw [q1_layered_paired_reduced_compression]
  rw [q1_layered_paired_fine_factor,q1_layered_paired_coarse_factor]
  change (r • q1PairedCellParityPencil N ac tau)⁻¹ - (1/2 : ℂ) •
    (q1PairedCellParityTransfer N * ((r/2) • q1PairedCellCoarseGram N ac tau)⁻¹ *
      (q1PairedCellParityTransfer N)ᴴ) = r⁻¹ • q1PairedCellRitzCorrection N ac tau
  rw [Matrix.inv_smul _ r hdF,Matrix.inv_smul _ (r/2) hdC]
  simp only [invOf_eq_inv,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    q1PairedCellRitzCorrection,smul_sub]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [hr]
  rfl

end QuantumAlgorithmResearch.RitzQuantumAccess

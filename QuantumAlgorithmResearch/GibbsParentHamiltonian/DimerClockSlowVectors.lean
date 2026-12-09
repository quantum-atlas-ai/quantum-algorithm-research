import QuantumAlgorithmResearch.GibbsParentHamiltonian.DimerClockSourceEntries

/-! Clock-independent population invariant sector, ground vector, and slow modes.
The four coordinates below correspond to |00⟩⟨00| through |11⟩⟨11|. -/
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def dimerDiagonalVector (r s t u : ℂ) : Fin 16 → ℂ :=
  Pi.single 0 r + Pi.single 5 s + Pi.single 10 t + Pi.single 15 u

theorem dimerColumnMatrix_diagonal_action (a : ℝ) (z r s t u : ℂ) :
    let g : ℂ := (Real.exp (-(a^2)) : ℂ)
    let A : ℂ := (8 * Real.exp (-(a^2)) * Real.exp a : ℝ)
    let B : ℂ := (8 * Real.exp (-(a^2)) * Real.exp (-a) : ℝ)
    (dimerColumnMatrix a z) *ᵥ dimerDiagonalVector r s t u =
      dimerDiagonalVector (A*r-4*g*(s+t)) (B*s-4*g*(r+u))
        (B*t-4*g*(r+u)) (A*u-4*g*(s+t)) := by
  dsimp only
  ext i
  simp only [dimerDiagonalVector, mulVec_add, mulVec_single, Pi.add_apply,
    Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply, dimerColumnMatrix_apply, Pi.single_apply]
  fin_cases i <;> simp (config := {decide := true}) [dimerSourceXorEntry] <;> ring

/-- The Gibbs half-density on the diagonal is proportional to this unit-free
vector: even parity weight 1, odd parity weight exp(a). -/
theorem dimerColumnMatrix_groundVector (a : ℝ) (z : ℂ) :
    (dimerColumnMatrix a z) *ᵥ dimerDiagonalVector 1 (Real.exp a) (Real.exp a) 1 = 0 := by
  rw [dimerColumnMatrix_diagonal_action]
  have h : (Real.exp (-a) : ℂ) * (Real.exp a : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  let g : ℂ := (Real.exp (-(a^2)) : ℂ)
  let p : ℂ := (Real.exp a : ℂ)
  let q : ℂ := (Real.exp (-a) : ℂ)
  have he : 8*g*p*1-4*g*(p+p)=0 := by ring
  have ho : 8*g*q*p-4*g*(1+1)=0 := by linear_combination (8*g)*h
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  change dimerDiagonalVector (8*g*p*1-4*g*(p+p)) (8*g*q*p-4*g*(1+1))
    (8*g*q*p-4*g*(1+1)) (8*g*p*1-4*g*(p+p)) = 0
  rw [he, ho]
  simp [dimerDiagonalVector]

theorem dimerColumnMatrix_evenSlow (a : ℝ) (z : ℂ) :
    let A : ℂ := (8 * Real.exp (-(a^2)) * Real.exp a : ℝ)
    (dimerColumnMatrix a z) *ᵥ dimerDiagonalVector 1 0 0 (-1) =
      A • dimerDiagonalVector 1 0 0 (-1) := by
  rw [dimerColumnMatrix_diagonal_action]
  ext i
  simp [dimerDiagonalVector, Pi.single_apply]
  split_ifs <;> ring

theorem dimerColumnMatrix_oddSlow (a : ℝ) (z : ℂ) :
    let B : ℂ := (8 * Real.exp (-(a^2)) * Real.exp (-a) : ℝ)
    (dimerColumnMatrix a z) *ᵥ dimerDiagonalVector 0 1 (-1) 0 =
      B • dimerDiagonalVector 0 1 (-1) 0 := by
  rw [dimerColumnMatrix_diagonal_action]
  ext i
  simp [dimerDiagonalVector, Pi.single_apply]
  split_ifs <;> ring

#print axioms dimerColumnMatrix_groundVector
#print axioms dimerColumnMatrix_evenSlow
#print axioms dimerColumnMatrix_oddSlow
end QuantumAlgorithmResearch.GibbsParentHamiltonian

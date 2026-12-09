import QuantumAlgorithmResearch.GibbsParentHamiltonian.PartialPolarFamilyRecovery
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ChosenSpectralMultiplier

/-!
# Actual Gaussian recovery for energy-homogeneous partial columns

A partial monomial is a special case: extend its supported permutation to a
unitary U and retain a diagonal subset of its columns. The hypotheses below
also allow rotations inside degenerate energy eigenspaces. The true Gaussian
filter, not an arbitrary positive matrix with an assumed commutator estimate,
supplies the spectral gap and both modular norm bounds.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- Retain an arbitrary subset of the columns of a unitary, including none. -/
noncomputable def partialColumnPhase (U : Operator D) (active : Fin D → Bool) : Operator D :=
  U * Matrix.diagonal (fun j => if active j then (1 : ℂ) else 0)

noncomputable def partialColumnSingular (active : Fin D → Bool)
    (ν : Fin D → ℝ) (β : ℝ) (j : Fin D) : ℝ :=
  if active j then dllGaussianFilter β (ν j) else 0

/-- Each active column has one actual energy difference. This condition
imposes no bound on the total number or spacing of those differences. -/
def PartialColumnEnergy (lam ν : Fin D → ℝ) (U : Operator D) (active : Fin D → Bool) : Prop :=
  ∀ i j, active j = true → U i j ≠ 0 → lam i - lam j = ν j

theorem partialColumn_gaussian (lam ν : Fin D → ℝ) (U : Operator D)
    (active : Fin D → Bool) (he : PartialColumnEnergy lam ν U active) (β : ℝ) :
    bohrMultiplier lam (fun v => (dllGaussianFilter β v : ℂ)) (partialColumnPhase U active) =
      U * Matrix.diagonal (fun j => (partialColumnSingular active ν β j : ℂ)) := by
  ext i j
  simp only [bohrMultiplier, partialColumnPhase, partialColumnSingular, Matrix.mul_diagonal]
  by_cases ha : active j = true
  · by_cases hz : U i j = 0
    · simp [ha, hz]
    · simp [ha, he i j ha hz, mul_comm]
  · simp [ha]

private theorem partialColumn_modular (lam ν : Fin D → ℝ) (U : Operator D)
    (active : Fin D → Bool) (he : PartialColumnEnergy lam ν U active) (β c : ℝ) :
    Matrix.diagonal (fun i => (Real.exp (c * lam i) : ℂ)) *
        (U * Matrix.diagonal (fun j => (partialColumnSingular active ν β j : ℂ))) *
        Matrix.diagonal (fun i => (Real.exp (-c * lam i) : ℂ)) =
      U * Matrix.diagonal (fun j =>
        if active j then ((Real.exp (c * ν j) * dllGaussianFilter β (ν j) : ℝ) : ℂ) else 0) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, partialColumnSingular]
  by_cases ha : active j = true
  · by_cases hz : U i j = 0
    · simp [ha, hz]
    · have hg : Real.exp (c * lam i) * Real.exp (-c * lam j) =
          Real.exp (c * ν j) := by
        rw [← Real.exp_add, ← he i j ha hz]
        congr 1
        ring
      simp only [ha, ↓reduceIte]
      calc
        _ = ((Real.exp (c * lam i) * Real.exp (-c * lam j) : ℝ) : ℂ) *
            (U i j * (dllGaussianFilter β (ν j) : ℂ)) := by push_cast; ring
        _ = _ := by rw [hg]; push_cast; ring
  · simp [ha]

private theorem partialColumn_modular_scalar (β v s : ℝ) (hs : s ^ 2 = 1) :
    Real.exp ((s * β / 4) * v) * dllGaussianFilter β v ≤ Real.exp (1 / 8) := by
  rw [dllGaussianFilter, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [sq_nonneg (β * v - s), hs]

private theorem partialColumn_diagonal_norm [NeZero D] (U : Operator D)
    (hU : Uᴴ * U = 1) (active : Fin D → Bool) (ν : Fin D → ℝ)
    (β s : ℝ) (hs : s ^ 2 = 1) :
    ‖U * Matrix.diagonal (fun j =>
      if active j then ((Real.exp ((s * β / 4) * ν j) *
        dllGaussianFilter β (ν j) : ℝ) : ℂ) else 0)‖ ≤ Real.exp (1 / 8) := by
  have hd : ‖Matrix.diagonal (fun j =>
      if active j then ((Real.exp ((s * β / 4) * ν j) *
        dllGaussianFilter β (ν j) : ℝ) : ℂ) else 0)‖ ≤ Real.exp (1 / 8) := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
    intro j
    by_cases ha : active j = true
    · simp only [ha, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (dllGaussianFilter_nonneg _ _))]
      exact partialColumn_modular_scalar β (ν j) s hs
    · simpa [ha] using (Real.exp_nonneg (1 / 8 : ℝ))
  calc
    _ ≤ ‖U‖ * ‖Matrix.diagonal (fun j =>
      if active j then ((Real.exp ((s * β / 4) * ν j) *
        dllGaussianFilter β (ν j) : ℝ) : ℂ) else 0)‖ := norm_mul_le _ _
    _ ≤ _ := by rw [opNorm_eq_one_of_unitary U hU, one_mul]; exact hd

/-- Both exact quarter-Gibbs multipliers of the actual filtered row have
the universal induced-norm bound exp(1/8). -/
theorem partialColumn_gaussian_multiplier_bounds [NeZero D]
    (lam ν : Fin D → ℝ) (U : Operator D) (hU : Uᴴ * U = 1)
    (active : Fin D → Bool) (he : PartialColumnEnergy lam ν U active) (β : ℝ) :
    let Q := bohrMultiplier lam (fun v => (dllGaussianFilter β v : ℂ)) (partialColumnPhase U active)
    ‖sharp (gibbsDiag lam β) Q‖ ≤ Real.exp (1 / 8) ∧
      ‖flat (gibbsDiag lam β) Q‖ ≤ Real.exp (1 / 8) := by
  dsimp only
  rw [partialColumn_gaussian lam ν U active he β]
  constructor
  · rw [sharp_gibbsDiag_eq_exponential_conj]
    have heq := partialColumn_modular lam ν U active he β (-β/4)
    simp only [neg_div, neg_neg] at heq ⊢
    rw [heq]
    simpa only [neg_one_mul, neg_div] using
      partialColumn_diagonal_norm U hU active ν β (-1) (by norm_num)
  · rw [flat_gibbsDiag_eq_exponential_conj]
    have heq := partialColumn_modular lam ν U active he β (β/4)
    simp only [neg_div]
    rw [heq]
    simpa only [one_mul] using
      partialColumn_diagonal_norm U hU active ν β 1 (by norm_num)

theorem partialColumn_singular_gap (active : Fin D → Bool) (ν : Fin D → ℝ)
    (β R : ℝ) (hr : ∀ j, active j = true → |ν j| ≤ R) (j : Fin D) :
    partialColumnSingular active ν β j = 0 ∨
      Real.exp (-(β^2 * R^2)/8) ≤ partialColumnSingular active ν β j := by
  by_cases ha : active j = true
  · right
    simp only [partialColumnSingular, ha, ↓reduceIte, dllGaussianFilter]
    apply Real.exp_le_exp.mpr
    have hv := pow_le_pow_left₀ (abs_nonneg (ν j)) (hr j ha) 2
    rw [sq_abs] at hv
    have hh := mul_le_mul_of_nonneg_left hv (sq_nonneg β)
    linarith only [hh]
  · left
    simp [partialColumnSingular, ha]

theorem partialColumn_support (U : Operator D) (active : Fin D → Bool)
    (ν : Fin D → ℝ) (β : ℝ) :
    partialColumnPhase U active =
      U * Matrix.diagonal (fun j =>
        if partialColumnSingular active ν β j = 0 then (0 : ℂ) else 1) := by
  unfold partialColumnPhase
  congr 2
  funext j
  have hp : dllGaussianFilter β (ν j) ≠ 0 := (dllGaussianFilter_pos β (ν j)).ne'
  by_cases ha : active j = true <;> simp [partialColumnSingular, ha, hp]

/-- The actual real even Gaussian commutes with taking the adjoint. -/
theorem partialColumn_filter_adjoint (lam : Fin D → ℝ) (β : ℝ) (A : Operator D) :
    (bohrMultiplier lam (fun v => (dllGaussianFilter β v : ℂ)) A)ᴴ =
      bohrMultiplier lam (fun v => (dllGaussianFilter β v : ℂ)) Aᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, bohrMultiplier, map_mul, Complex.star_def,
    Complex.conj_ofReal]
  rw [show lam j - lam i = -(lam i - lam j) by ring, dllGaussianFilter_even]

/-- Complete quantitative recovery for the actual Gaussian of a finite
adjoint-closed partial-column family, with no multiplier or recovery premise. -/
theorem partialColumn_gaussian_family_recovery {P : Type*} [Fintype P] [NeZero D]
    (lam : Fin D → ℝ) (U : P → Operator D) (active : P → Fin D → Bool)
    (ν : P → Fin D → ℝ) (β R : ℝ)
    (hU : ∀ p, (U p)ᴴ * U p = 1)
    (he : ∀ p, PartialColumnEnergy lam (ν p) (U p) (active p))
    (hr : ∀ p j, active p j = true → |ν p j| ≤ R)
    (e : P ≃ P)
    (hadj : ∀ p, (partialColumnPhase (U p) (active p))ᴴ =
      partialColumnPhase (U (e p)) (active (e p))) (Y : Operator D) :
    let m := Real.exp (-(β^2 * R^2)/8)
    ‖kmsCommutatorVector (gibbsDiag lam β) (fun p => partialColumnPhase (U p) (active p)) Y‖ ≤
      (m⁻¹ + 2 * Real.exp (1 / 4) * m⁻¹ ^ 3) *
        ‖kmsCommutatorVector (gibbsDiag lam β)
          (fun p => bohrMultiplier lam (fun v => (dllGaussianFilter β v : ℂ))
            (partialColumnPhase (U p) (active p))) Y‖ := by
  let V := fun p => partialColumnPhase (U p) (active p)
  let Q := fun p => bohrMultiplier lam (fun v => (dllGaussianFilter β v : ℂ)) (V p)
  have heq : Real.exp (1/8:ℝ)^2 = Real.exp (1/4) := by
    rw [sq, ← Real.exp_add]; norm_num
  have h := partialPolar_gibbs_family_recovery lam
    (fun p => partialColumnSingular (active p) (ν p) β) β
    (Real.exp (-(β^2 * R^2)/8)) (Real.exp (1/8)) (Real.exp_pos _) (Real.exp_nonneg _)
    (fun p j => partialColumn_singular_gap (active p) (ν p) β R (hr p) j)
    U Q V e hU (fun p => partialColumn_gaussian lam (ν p) (U p) (active p) (he p) β)
    (fun p => partialColumn_support (U p) (active p) (ν p) β)
    (fun p => by dsimp only [Q,V]; rw [partialColumn_filter_adjoint, hadj p])
    (fun p => (partialColumn_gaussian_multiplier_bounds lam (ν p) (U p) (hU p) (active p) (he p) β).1)
    (fun p => (partialColumn_gaussian_multiplier_bounds lam (ν p) (U p) (hU p) (active p) (he p) β).2)
    Y
  rw [heq] at h
  exact h

#print axioms partialColumn_gaussian_family_recovery

end QuantumAlgorithmResearch.GibbsParentHamiltonian

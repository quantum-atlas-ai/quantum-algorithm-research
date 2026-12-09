module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianIncidentFilter

@[expose] public section

/-!
# Exact recovery from the complete incident Gaussian proposal

For a Hermitian involution P with [H, P H P] = 0, the actual full filtered
proposal Q is Hermitian and invertible. Its square and an exact recovery
formula use exponentials of D², where D = (H - P H P)/2. The proof does not
assume that Q commutes with H; generally it does not.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable section

variable {D : ℕ}

/-- Every involution reverses its own incident Hamiltonian. -/
theorem incidentHamiltonian_anticommute (H P : Operator D) (hPP : P * P = 1) :
    P * incidentHamiltonian H P = -(incidentHamiltonian H P * P) := by
  have hl : P * (P * H * P) = H * P := by
    simp only [← Matrix.mul_assoc, hPP, Matrix.one_mul]
  have hr : (P * H * P) * P = P * H := by
    rw [Matrix.mul_assoc (P * H) P P, hPP, Matrix.mul_one]
  unfold incidentHamiltonian
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hl, hr]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Squaring removes the sign reversal, without requiring H to commute with P. -/
theorem commute_involution_incidentSquare (H P : Operator D) (hPP : P * P = 1) :
    Commute P (incidentHamiltonian H P * incidentHamiltonian H P) := by
  change P * (incidentHamiltonian H P * incidentHamiltonian H P) =
    (incidentHamiltonian H P * incidentHamiltonian H P) * P
  rw [← Matrix.mul_assoc, incidentHamiltonian_anticommute H P hPP,
    neg_mul, Matrix.mul_assoc, incidentHamiltonian_anticommute H P hPP,
    mul_neg, neg_neg, ← Matrix.mul_assoc]

theorem incidentSquare_isHermitian (H P : Operator D)
    (hH : H.IsHermitian) (hP : P.IsHermitian) :
    (incidentHamiltonian H P * incidentHamiltonian H P).IsHermitian := by
  have hD := incidentHamiltonian_isHermitian H P hH hP
  change (incidentHamiltonian H P * incidentHamiltonian H P)ᴴ = _
  rw [Matrix.conjTranspose_mul, hD.eq]

/-- Conjugation by P fixes every exponential of the incident square. -/
theorem commute_involution_incidentSquare_exp (H P : Operator D)
    (hPP : P * P = 1) (z : ℂ) :
    Commute P (NormedSpace.exp
      (z • (incidentHamiltonian H P * incidentHamiltonian H P))) := by
  let S := incidentHamiltonian H P * incidentHamiltonian H P
  have hc : P * S = S * P := (commute_involution_incidentSquare H P hPP).eq
  have hconj : P * S * P = S := by
    rw [hc, Matrix.mul_assoc, hPP, Matrix.mul_one]
  have hu : IsUnit P := ⟨⟨P, P, hPP, hPP⟩, rfl⟩
  have hi : P⁻¹ = P := Matrix.inv_eq_left_inv hPP
  have he : NormedSpace.exp (z • S) = P * NormedSpace.exp (z • S) * P := by
    have h := Matrix.exp_conj P (z • S) hu
    rw [hi, Matrix.mul_smul, Matrix.smul_mul, hconj] at h
    exact h
  change P * NormedSpace.exp (z • S) = NormedSpace.exp (z • S) * P
  calc
    _ = P * (P * NormedSpace.exp (z • S) * P) := congrArg (P * ·) he
    _ = _ := by simp only [← Matrix.mul_assoc, hPP, Matrix.one_mul]

theorem incidentSquare_real_exp_isHermitian (H P : Operator D)
    (hH : H.IsHermitian) (hP : P.IsHermitian) (s : ℝ) :
    (NormedSpace.exp ((s : ℂ) •
      (incidentHamiltonian H P * incidentHamiltonian H P))).IsHermitian := by
  apply Matrix.IsHermitian.exp
  have hs := incidentSquare_isHermitian H P hH hP
  change ((s : ℂ) • (incidentHamiltonian H P * incidentHamiltonian H P))ᴴ = _
  simp only [Matrix.conjTranspose_smul, hs.eq]
  simp

/-- The full physical filtered proposal is Hermitian, including complex input matrices. -/
theorem physicalFilteredProposal_involution_isHermitian
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    (physicalFilteredProposal H hH β P).IsHermitian := by
  rw [physicalFilteredProposal_involution_eq_incidentGaussian H hH β P hP hPP hcomm]
  have he := incidentSquare_real_exp_isHermitian H P hH hP (-(β ^ 2) / 2)
  have hc := commute_involution_incidentSquare_exp H P hPP
    (((-(β ^ 2) / 2 : ℝ) : ℂ))
  change (P * NormedSpace.exp _)ᴴ = P * NormedSpace.exp _
  rw [Matrix.conjTranspose_mul, he.eq, hP.eq, hc.eq]

/-- Invertibility is obtained from the actual proposal identity, not assumed as a gap. -/
theorem physicalFilteredProposal_involution_isUnit
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    IsUnit (physicalFilteredProposal H hH β P) := by
  rw [physicalFilteredProposal_involution_eq_incidentGaussian H hH β P hP hPP hcomm]
  exact (show IsUnit P from ⟨⟨P, P, hPP, hPP⟩, rfl⟩).mul (Matrix.isUnit_exp _)

/-- The actual proposal square is a positive scalar function of D². -/
theorem physicalFilteredProposal_involution_square
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    physicalFilteredProposal H hH β P * physicalFilteredProposal H hH β P =
      NormedSpace.exp (((-(β ^ 2) : ℝ) : ℂ) •
        (incidentHamiltonian H P * incidentHamiltonian H P)) := by
  let S := incidentHamiltonian H P * incidentHamiltonian H P
  let E := NormedSpace.exp (((-(β ^ 2) / 2 : ℝ) : ℂ) • S)
  have hc : P * E = E * P :=
    (commute_involution_incidentSquare_exp H P hPP _).eq
  have hs : (((-(β ^ 2) / 2 : ℝ) : ℂ) • S) +
      (((-(β ^ 2) / 2 : ℝ) : ℂ) • S) = (((-(β ^ 2) : ℝ) : ℂ) • S) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [physicalFilteredProposal_involution_eq_incidentGaussian H hH β P hP hPP hcomm]
  change (P * E) * (P * E) = _
  calc
    _ = P * (E * P) * E := by simp only [Matrix.mul_assoc]
    _ = P * (P * E) * E := by rw [← hc]
    _ = E * E := by simp only [← Matrix.mul_assoc, hPP, Matrix.one_mul]
    _ = _ := by
      dsimp only [E]
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), hs]

/-- Exact inverse-square recovery, with the original unnormalised involution intact. -/
theorem physicalFilteredProposal_involution_recover
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    physicalFilteredProposal H hH β P *
      NormedSpace.exp ((((β ^ 2) / 2 : ℝ) : ℂ) •
        (incidentHamiltonian H P * incidentHamiltonian H P)) = P := by
  let S := incidentHamiltonian H P * incidentHamiltonian H P
  have hc : Commute (((-(β ^ 2) / 2 : ℝ) : ℂ) • S)
      ((((β ^ 2) / 2 : ℝ) : ℂ) • S) := by
    change _ * _ = _ * _
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  have hs : (((-(β ^ 2) / 2 : ℝ) : ℂ) • S) +
      ((((β ^ 2) / 2 : ℝ) : ℂ) • S) = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    push_cast
    ring
  rw [physicalFilteredProposal_involution_eq_incidentGaussian H hH β P hP hPP hcomm]
  change (P * NormedSpace.exp _) * NormedSpace.exp _ = P
  rw [Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ hc, hs,
    NormedSpace.exp_zero, Matrix.mul_one]

end

end QuantumAlgorithmResearch.GibbsParentHamiltonian

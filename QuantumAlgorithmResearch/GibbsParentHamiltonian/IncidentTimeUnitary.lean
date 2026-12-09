module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentTimeComparison
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Exact incident unitary group and its half-time displacement

These statements concern the actual exponential of the incident Hamiltonian.
Both the Gibbs weight and the filtered proposal come from the same total H.
The half-time displacement is bounded without a spectral-spacing premise.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable section

variable {D : ℕ}

theorem hermFunctionalCalculus_conjTranspose_source
    (T : Operator D) (hT : T.IsHermitian) (f : ℝ → ℂ) :
    (hermFunctionalCalculus T hT f)ᴴ =
      hermFunctionalCalculus T hT (fun x => star (f x)) := by
  have hd : (Matrix.diagonal (fun i => f (hT.eigenvalues i)))ᴴ =
      Matrix.diagonal (fun i => star (f (hT.eigenvalues i))) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  simp only [hermFunctionalCalculus, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd,
    Matrix.mul_assoc]

theorem bohrPhase_star_time_source (x t : ℝ) :
    star (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase x t) = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase x (-t) := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem incidentTimeUnitary_conjTranspose
    (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (t : ℝ) : (incidentTimeUnitary H P t)ᴴ = incidentTimeUnitary H P (-t) := by
  simp only [incidentTimeUnitary_eq_functionalCalculus H hH P hP,
    hermFunctionalCalculus_conjTranspose_source, bohrPhase_star_time_source]

theorem incidentTimeUnitary_zero (H P : Operator D) :
    incidentTimeUnitary H P 0 = 1 := by
  simp [incidentTimeUnitary]

theorem incidentTimeUnitary_mul
    (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (s t : ℝ) :
    incidentTimeUnitary H P s * incidentTimeUnitary H P t =
      incidentTimeUnitary H P (s + t) := by
  simp only [incidentTimeUnitary_eq_functionalCalculus H hH P hP]
  rw [← hermFunctionalCalculus_mul]
  congr 1
  funext x
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem incidentTimeUnitary_star_mul
    (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (t : ℝ) : (incidentTimeUnitary H P t)ᴴ * incidentTimeUnitary H P t = 1 := by
  rw [incidentTimeUnitary_conjTranspose H hH P hP,
    incidentTimeUnitary_mul H hH P hP, neg_add_cancel, incidentTimeUnitary_zero]

theorem incidentTimeUnitary_mul_star
    (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (t : ℝ) : incidentTimeUnitary H P t * (incidentTimeUnitary H P t)ᴴ = 1 := by
  rw [incidentTimeUnitary_conjTranspose H hH P hP,
    incidentTimeUnitary_mul H hH P hP, add_neg_cancel, incidentTimeUnitary_zero]

theorem incidentTimeUnitary_half_mul
    (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (t : ℝ) :
    incidentTimeUnitary H P (t / 2) * incidentTimeUnitary H P (t / 2) =
      incidentTimeUnitary H P t := by
  rw [incidentTimeUnitary_mul H hH P hP]
  congr 1
  ring

theorem incidentTimeUnitary_commute_fourthRoot
    (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (hcomm : Commute H (P * H * P)) (β t : ℝ) :
    Commute (incidentTimeUnitary H P t) (fourthRoot (hermGibbs H hH β)) :=
  commute_fourthRoot_hermGibbs_of_commute H hH β _
    (incidentTimeUnitary_commute_hamiltonian H hH P hP hcomm t)

/-- The involution reverses the actual incident flow, with its original time scale. -/
theorem involution_mul_incidentTimeUnitary
    (H P : Operator D) (hPP : P * P = 1) (t : ℝ) :
    P * incidentTimeUnitary H P t = incidentTimeUnitary H P (-t) * P := by
  let T := incidentHamiltonian H P
  have hPTP : P * T * P = -T := by
    rw [show P * T = -(T * P) from incidentHamiltonian_anticommute H P hPP,
      neg_mul, Matrix.mul_assoc, hPP, Matrix.mul_one]
  have hu : IsUnit P := ⟨⟨P, P, hPP, hPP⟩, rfl⟩
  have hi : P⁻¹ = P := Matrix.inv_eq_left_inv hPP
  have hs : (((-2 * t : ℝ) : ℂ) * Complex.I) • (-T) =
      (((-2 * (-t) : ℝ) : ℂ) * Complex.I) • T := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    push_cast
    ring
  have he := Matrix.exp_conj P ((((-2 * t : ℝ) : ℂ) * Complex.I) • T) hu
  rw [hi, Matrix.mul_smul, Matrix.smul_mul, hPTP, hs] at he
  change P * NormedSpace.exp _ = NormedSpace.exp _ * P
  rw [he]
  simp only [Matrix.mul_assoc, hPP, Matrix.mul_one]
  rfl

/-- The complete filtered proposal reverses the same incident unitary. -/
theorem physicalFilteredProposal_mul_incidentTimeUnitary
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (t : ℝ) :
    physicalFilteredProposal H hH β P * incidentTimeUnitary H P t =
      (incidentTimeUnitary H P t)ᴴ * physicalFilteredProposal H hH β P := by
  let F := NormedSpace.exp (((-(β ^ 2) / 2 : ℝ) : ℂ) •
    (incidentHamiltonian H P * incidentHamiltonian H P))
  have hFT : Commute F (incidentHamiltonian H P) := by
    have hc : Commute (incidentHamiltonian H P * incidentHamiltonian H P)
        (incidentHamiltonian H P) := by
      change (_ * _) * _ = _ * (_ * _)
      exact Matrix.mul_assoc _ _ _
    exact (hc.smul_left _).exp_left
  have hFV : Commute F (incidentTimeUnitary H P t) :=
    (hFT.smul_right _).exp_right
  rw [physicalFilteredProposal_involution_eq_incidentGaussian H hH β P hP hPP hcomm,
    incidentTimeUnitary_conjTranspose H hH P hP]
  change (P * F) * incidentTimeUnitary H P t = incidentTimeUnitary H P (-t) * (P * F)
  rw [Matrix.mul_assoc, hFV.eq, ← Matrix.mul_assoc,
    involution_mul_incidentTimeUnitary H P hPP, Matrix.mul_assoc]

/-- The two half-time conjugations have one full-time incident commutator cost. -/
theorem kmsNorm_incident_halfTime_sub_le [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian)
    (hcomm : Commute H (P * H * P)) (t : ℝ) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (incidentTimeUnitary H P (t / 2) * Y * (incidentTimeUnitary H P (t / 2))ᴴ -
          (incidentTimeUnitary H P (t / 2))ᴴ * Y * incidentTimeUnitary H P (t / 2)) ≤
      (2 * |t|) * kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) := by
  rw [incidentTimeUnitary_conjTranspose H hH P hP]
  have hhalf : -(t / 2) + t = t / 2 := by ring
  have hhalf' : t + -(t / 2) = t / 2 := by ring
  have heq :
      incidentTimeUnitary H P (t / 2) * Y * incidentTimeUnitary H P (-(t / 2)) -
        incidentTimeUnitary H P (-(t / 2)) * Y * incidentTimeUnitary H P (t / 2) =
      incidentTimeUnitary H P (-(t / 2)) *
        (incidentTimeUnitary H P t * Y - Y * incidentTimeUnitary H P t) *
        incidentTimeUnitary H P (-(t / 2)) := by
    have hl : incidentTimeUnitary H P (-(t / 2)) * incidentTimeUnitary H P t =
        incidentTimeUnitary H P (t / 2) := by
      rw [incidentTimeUnitary_mul H hH P hP, hhalf]
    have hr : incidentTimeUnitary H P t * incidentTimeUnitary H P (-(t / 2)) =
        incidentTimeUnitary H P (t / 2) := by
      rw [incidentTimeUnitary_mul H hH P hP, hhalf']
    calc
      _ = (incidentTimeUnitary H P (-(t / 2)) * incidentTimeUnitary H P t) * Y *
          incidentTimeUnitary H P (-(t / 2)) -
          incidentTimeUnitary H P (-(t / 2)) * Y *
            (incidentTimeUnitary H P t * incidentTimeUnitary H P (-(t / 2))) := by
        rw [hl, hr]
      _ = _ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [heq]
  have h := kmsNorm_sandwiched_commutator_le (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)
    (incidentTimeUnitary H P (-(t / 2))) (incidentTimeUnitary H P t)
    (incidentTimeUnitary H P (-(t / 2))) Y
  rw [sharp_hermGibbs_eq_of_commute H hH β _
      (incidentTimeUnitary_commute_hamiltonian H hH P hP hcomm (-(t / 2))),
    flat_hermGibbs_eq_of_commute H hH β _
      (incidentTimeUnitary_commute_hamiltonian H hH P hP hcomm (-(t / 2)))] at h
  have hcost : ‖incidentTimeUnitary H P (-(t / 2))‖ *
      ‖incidentTimeUnitary H P (-(t / 2))‖ ≤ 1 := by
    have hn := opNorm_incidentTimeUnitary_le_one H hH P hP (-(t / 2))
    simpa only [one_mul] using mul_le_mul hn hn (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  exact (h.trans (mul_le_mul_of_nonneg_right hcost (Real.sqrt_nonneg _))).trans
    (by simpa only [one_mul] using
      kmsNorm_incidentTimeUnitary_commutator_le H hH β P hP hcomm t Y)

end

end QuantumAlgorithmResearch.GibbsParentHamiltonian

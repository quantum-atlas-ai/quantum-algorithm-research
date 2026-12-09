module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingFunctionalCalculus
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianIncidentFilter
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# Scalar functional-calculus bounds in the same physical Gibbs norm

The weighted bound assumes only that the Hermitian observable commutes
with the actual total Hamiltonian. Commutation with its Gibbs quarter
root is proved, and the estimate is applied to the actual thermal
sandwich. No simultaneous eigenbasis is supplied as an input.

The pair version compares two possibly complex scalar functions on the
complete spectrum. It will also support inverse-filter recovery.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

theorem sourceHSNorm_hermPhysicalCoordinates
    (T : Operator D) (hT : T.IsHermitian) (X : Operator D) :
    sourceHSNorm (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates T hT X) = sourceHSNorm X := by
  unfold sourceHSNorm Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates
  rw [hsInner_unitary_conj _ _ _ (hermUnitary_star_mul T hT)]

theorem sourceHSNorm_hermEnergyCoordinates
    (T : Operator D) (hT : T.IsHermitian) (X : Operator D) :
    sourceHSNorm (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates T hT X) = sourceHSNorm X := by
  have h := sourceHSNorm_hermPhysicalCoordinates T hT (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates T hT X)
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse] using h.symm

/-- The scalar pairwise comparison acts on all entries of the actual HS vector. -/
theorem sourceHSNorm_hermFunctionalCalculus_commutator_le
    (T : Operator D) (hT : T.IsHermitian) (f g : ℝ → ℂ)
    (L : ℝ) (hL : 0 ≤ L)
    (hfg : ∀ i j, ‖f (hT.eigenvalues i) - f (hT.eigenvalues j)‖ ≤
      L * ‖g (hT.eigenvalues i) - g (hT.eigenvalues j)‖)
    (Y : Operator D) :
    sourceHSNorm (hermFunctionalCalculus T hT f * Y -
        Y * hermFunctionalCalculus T hT f) ≤
      L * sourceHSNorm (hermFunctionalCalculus T hT g * Y -
        Y * hermFunctionalCalculus T hT g) := by
  have hone : Matrix.diagonal (fun _ : Fin D => (1 : ℂ)) = (1 : Operator D) := by
    ext i j
    simp
  have he := diagonalHSEnergy_commutator_le (fun _ : Fin D => (1 : ℂ))
    (fun i => f (hT.eigenvalues i)) (fun i => g (hT.eigenvalues i))
    L hL hfg (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates T hT Y)
  simp only [diagonalHSEnergy, hone, Matrix.one_mul, Matrix.mul_one] at he
  have hs := Real.sqrt_le_sqrt he
  have hn : sourceHSNorm
        (Matrix.diagonal (fun i => f (hT.eigenvalues i)) * Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates T hT Y -
          Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates T hT Y * Matrix.diagonal (fun i => f (hT.eigenvalues i))) ≤
      L * sourceHSNorm
        (Matrix.diagonal (fun i => g (hT.eigenvalues i)) * Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates T hT Y -
          Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates T hT Y * Matrix.diagonal (fun i => g (hT.eigenvalues i))) := by
    simpa only [sourceHSNorm, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq_eq_abs,
      abs_of_nonneg hL] using hs
  rw [← sourceHSNorm_hermEnergyCoordinates T hT
      (hermFunctionalCalculus T hT f * Y - Y * hermFunctionalCalculus T hT f),
    ← sourceHSNorm_hermEnergyCoordinates T hT
      (hermFunctionalCalculus T hT g * Y - Y * hermFunctionalCalculus T hT g)]
  simpa only [hermEnergyCoordinates_sub, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates_mul,
    hermEnergyCoordinates_hermFunctionalCalculus] using hn

/-- Exact sandwich transport when the observable commutes with the quarter root. -/
theorem thermalSandwich_commutator_of_commute
    (ρ A Y : Operator D) (hcomm : Commute A (fourthRoot ρ)) :
    thermalSandwich ρ (A * Y - Y * A) =
      A * thermalSandwich ρ Y - thermalSandwich ρ Y * A := by
  have hl : fourthRoot ρ * (A * Y) * fourthRoot ρ =
      A * (fourthRoot ρ * Y * fourthRoot ρ) := by
    calc
      _ = (fourthRoot ρ * A) * Y * fourthRoot ρ := by simp only [Matrix.mul_assoc]
      _ = (A * fourthRoot ρ) * Y * fourthRoot ρ :=
        congrArg (fun X : Operator D => X * Y * fourthRoot ρ) hcomm.eq.symm
      _ = _ := by simp only [Matrix.mul_assoc]
  have hr : fourthRoot ρ * (Y * A) * fourthRoot ρ =
      (fourthRoot ρ * Y * fourthRoot ρ) * A := by
    calc
      _ = (fourthRoot ρ * Y) * (A * fourthRoot ρ) := by simp only [Matrix.mul_assoc]
      _ = (fourthRoot ρ * Y) * (fourthRoot ρ * A) :=
        congrArg (fun X : Operator D => (fourthRoot ρ * Y) * X) hcomm.eq
      _ = _ := by simp only [Matrix.mul_assoc]
  simpa only [thermalSandwich, Matrix.mul_sub, Matrix.sub_mul] using
    congrArg₂ (fun X Z : Operator D => X - Z) hl hr

/--
An actual same-Gibbs weighted comparison of two scalar functional calculi.
Only scalar values on T's own full spectrum are compared; H's Gibbs state
is neither replaced by a Gibbs state of T nor assumed diagonal with T.
-/
theorem kmsNorm_hermGibbs_functionalCalculus_commutator_le
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (T : Operator D) (hT : T.IsHermitian) (hcomm : Commute T H)
    (f g : ℝ → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hfg : ∀ i j, ‖f (hT.eigenvalues i) - f (hT.eigenvalues j)‖ ≤
      L * ‖g (hT.eigenvalues i) - g (hT.eigenvalues j)‖)
    (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (hermFunctionalCalculus T hT f * Y - Y * hermFunctionalCalculus T hT f) ≤
      L * kmsNorm (hermGibbs H hH β)
        (hermFunctionalCalculus T hT g * Y - Y * hermFunctionalCalculus T hT g) := by
  have hTR := commute_fourthRoot_hermGibbs_of_commute H hH β T hcomm
  have hRf := commute_hermFunctionalCalculus_of_commute T hT
    (fourthRoot (hermGibbs H hH β)) hTR.symm f
  have hRg := commute_hermFunctionalCalculus_of_commute T hT
    (fourthRoot (hermGibbs H hH β)) hTR.symm g
  have h := sourceHSNorm_hermFunctionalCalculus_commutator_le T hT f g L hL hfg
    (thermalSandwich (hermGibbs H hH β) Y)
  rw [← thermalSandwich_commutator_of_commute _ _ _ hRf.symm,
    ← thermalSandwich_commutator_of_commute _ _ _ hRg.symm,
    ← kmsNorm_eq_sourceHSNorm, ← kmsNorm_eq_sourceHSNorm] at h
  exact h

/-- Physical scalar Lipschitz transport, derived without a common-basis premise. -/
theorem kmsNorm_hermGibbs_scalar_lipschitz_commutator
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (T : Operator D) (hT : T.IsHermitian) (hcomm : Commute T H)
    (f : ℝ → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ i j, ‖f (hT.eigenvalues i) - f (hT.eigenvalues j)‖ ≤
      L * |hT.eigenvalues i - hT.eigenvalues j|)
    (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (hermFunctionalCalculus T hT f * Y - Y * hermFunctionalCalculus T hT f) ≤
      L * kmsNorm (hermGibbs H hH β) (T * Y - Y * T) := by
  have hfg : ∀ i j, ‖f (hT.eigenvalues i) - f (hT.eigenvalues j)‖ ≤
      L * ‖(hT.eigenvalues i : ℂ) - (hT.eigenvalues j : ℂ)‖ := by
    intro i j
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hf i j
  simpa only [hermFunctionalCalculus_id] using
    kmsNorm_hermGibbs_functionalCalculus_commutator_le H hH β T hT hcomm
      f (fun x => (x : ℂ)) L hL hfg Y

/-- The incident observable commutes with the actual total Hamiltonian. -/
theorem incidentHamiltonian_commute_hamiltonian
    (H P : Operator D) (hcomm : Commute H (P * H * P)) :
    Commute (incidentHamiltonian H P) H := by
  change incidentHamiltonian H P * H = H * incidentHamiltonian H P
  simp only [incidentHamiltonian, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.mul_sub]
  rw [hcomm.eq]

/-- The exact local time-symbol constant now acts in original physical coordinates. -/
theorem kmsNorm_hermGibbs_dllLocalTimeSymbol_commutator
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (T : Operator D) (hT : T.IsHermitian) (hcomm : Commute T H)
    (q : ℝ → ℝ) (Lq M : ℝ) (hLq : 0 ≤ Lq) (hM : 0 ≤ M)
    (hq : ∀ i j, |q (2 * hT.eigenvalues i) - q (2 * hT.eigenvalues j)| ≤
      Lq * |2 * hT.eigenvalues i - 2 * hT.eigenvalues j|)
    (hbound : ∀ i, |q (2 * hT.eigenvalues i)| ≤ M)
    (t : ℝ) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (hermFunctionalCalculus T hT (dllLocalTimeSymbol q t) * Y -
          Y * hermFunctionalCalculus T hT (dllLocalTimeSymbol q t)) ≤
      (2 * (Lq + M * |t|)) * kmsNorm (hermGibbs H hH β) (T * Y - Y * T) := by
  apply kmsNorm_hermGibbs_scalar_lipschitz_commutator H hH β T hT hcomm
    (dllLocalTimeSymbol q t) (2 * (Lq + M * |t|)) (by positivity) _ Y
  intro i j
  exact dllLocalTimeSymbol_sub_le q Lq M t (hT.eigenvalues i) (hT.eigenvalues j)
    hM (hq i j) (hbound j)

/-- In the actual incident application, the required commutation is a conclusion. -/
theorem kmsNorm_hermGibbs_incident_dllLocalTimeSymbol_commutator
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian)
    (hcomm : Commute H (P * H * P))
    (q : ℝ → ℝ) (Lq M : ℝ) (hLq : 0 ≤ Lq) (hM : 0 ≤ M)
    (hq : ∀ i j,
      |q (2 * (incidentHamiltonian_isHermitian H P hH hP).eigenvalues i) -
        q (2 * (incidentHamiltonian_isHermitian H P hH hP).eigenvalues j)| ≤
      Lq * |2 * (incidentHamiltonian_isHermitian H P hH hP).eigenvalues i -
        2 * (incidentHamiltonian_isHermitian H P hH hP).eigenvalues j|)
    (hbound : ∀ i,
      |q (2 * (incidentHamiltonian_isHermitian H P hH hP).eigenvalues i)| ≤ M)
    (t : ℝ) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (hermFunctionalCalculus (incidentHamiltonian H P)
            (incidentHamiltonian_isHermitian H P hH hP) (dllLocalTimeSymbol q t) * Y -
          Y * hermFunctionalCalculus (incidentHamiltonian H P)
            (incidentHamiltonian_isHermitian H P hH hP) (dllLocalTimeSymbol q t)) ≤
      (2 * (Lq + M * |t|)) * kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) :=
  kmsNorm_hermGibbs_dllLocalTimeSymbol_commutator H hH β
    (incidentHamiltonian H P) (incidentHamiltonian_isHermitian H P hH hP)
    (incidentHamiltonian_commute_hamiltonian H P hcomm)
    q Lq M hLq hM hq hbound t Y

end QuantumAlgorithmResearch.GibbsParentHamiltonian

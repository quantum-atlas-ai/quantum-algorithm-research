import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCenteredComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodeUpperComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Noncommuting finite-node upper comparison for the complete CKG source

Every finite node energy is the actual phased Bohr source of the complete
physical proposals at the same-H evolved input, and the complete CKG plain
form is exactly the positive Gaussian average, of variance `β²/8`, of the
complete DLL plain form at that evolved input. The Gaussian frame is kept,
never discarded. Consequently a proved DLL time/plain comparison is inherited
by the CKG time/plain pair with the same constant, and summing the actual
positive finite node weights yields the node energy upper comparison

`E_CKGnodes <= (∑ i, weights i * R^2 * exp (2 * κ * |times i|)) * E_CKGplain`,

together with the same factor for the actual minimum positive node gap of a
probability-weighted nonnegative rule. The explicit endpoint is the original
model on `|β| * k * K <= 1/8`, where the centered ratio is at most `19 / 17`
and the coefficient is
`(19 / 17) ^ 2 * ∑ i, weights i * exp (2 * κ * |times i|)`; `hrad`, the
centered error bound and the ratio bound are all derived, never supplied.

All statements keep the full original `normalizedLocalPauli` proposals, the
same Hamiltonian and Gibbs state, and the repeated-frequency cross terms of
the original source. No source comparison, matrix bound, or gap premise is
assumed. Nothing here asserts an approximation to a continuous parent
Hamiltonian, and no Loewner lower bound `E_nodes >= E0` is claimed.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-! ### Composition of the same-H real-time flow -/

theorem bohrPhase_mul_self (ν s t : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν s * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν t = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν (s + t) := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

section FlowComposition

variable {D : ℕ}

theorem bohrEvolution_add (lam : Fin D → ℝ) (s t : ℝ) (X : Operator D) :
    bohrEvolution lam s (bohrEvolution lam t X) = bohrEvolution lam (s + t) X := by
  ext i j
  change Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) s * (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t * X i j) =
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) (s + t) * X i j
  rw [← mul_assoc, bohrPhase_mul_self]

theorem bohrEvolution_comm (lam : Fin D → ℝ) (s t : ℝ) (X : Operator D) :
    bohrEvolution lam s (bohrEvolution lam t X) = bohrEvolution lam t (bohrEvolution lam s X) := by
  rw [bohrEvolution_add, bohrEvolution_add, add_comm]

/-- Two times of the same physical flow compose by addition, hence commute. -/
theorem physicalRealTimeEvolution_add (H : Operator D) (hH : H.IsHermitian)
    (s t : ℝ) (X : Operator D) :
    physicalRealTimeEvolution H hH s (physicalRealTimeEvolution H hH t X) =
      physicalRealTimeEvolution H hH (s + t) X := by
  apply hermEnergyCoordinates_injective H hH
  simp only [hermEnergyCoordinates_physicalRealTimeEvolution]
  exact bohrEvolution_add hH.eigenvalues s t _

theorem physicalRealTimeEvolution_comm (H : Operator D) (hH : H.IsHermitian)
    (s t : ℝ) (X : Operator D) :
    physicalRealTimeEvolution H hH s (physicalRealTimeEvolution H hH t X) =
      physicalRealTimeEvolution H hH t (physicalRealTimeEvolution H hH s X) := by
  rw [physicalRealTimeEvolution_add, physicalRealTimeEvolution_add, add_comm]

end FlowComposition

/-! ### Exact bridges between the physical and matrix-unit families -/

section FamilyBridges

variable {D : ℕ}

/-- Every full proposal family is the matrix-unit family of its own entries. -/
theorem fullMatrixUnitFamily_eq_matrixUnitBohrFamily (F : Operator D) :
    fullMatrixUnitFamily F =
      matrixUnitBohrFamily Prod.fst Prod.snd (fun a => F a.1 a.2) := rfl

/-- The physical Bohr frequencies are the energy-eigenvalue differences. -/
theorem hermPhysicalBohrFrequencies_eq_matrixUnitBohrFrequencies
    (H : Operator D) (hH : H.IsHermitian) :
    hermPhysicalBohrFrequencies H hH =
      matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd := rfl

end FamilyBridges

/-! ### The positive exact Gaussian frame of the plain source -/

section GaussianFrame

variable {D : ℕ} {P : Type*} [Fintype P]

/-- The complete CKG plain energy is the actual Gaussian average, of variance
`β²/8`, of the complete DLL plain energy at the same-H evolved input. -/
theorem physicalCkgPlainEnergy_eq_gaussianAverage_dllPlainEvolved [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) :
    physicalCkgPlainEnergy H hH β A X =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ t, physicalDllPlainEnergy H hH β A
        (physicalRealTimeEvolution H hH (-t) X) ∂ckgPhaseMeasure β := by
  classical
  have hsum := sum_ckgSourcePlainForm_matrixUnits_re_eq_evolvedGaussianAverage
    (P := P) (J := fun _ => Fin D × Fin D) hH.eigenvalues β
    (fun _ => Prod.fst) (fun _ => Prod.snd)
    (fun p a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2)
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X)
  have hlhs : physicalCkgPlainEnergy H hH β A X =
      (∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2))
        (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X)).re) := by
    unfold physicalCkgPlainEnergy
    simp_rw [ckgSourcePlainForm_hermPhysicalBohrFamily,
      hermPhysicalBohrFrequencies_eq_matrixUnitBohrFrequencies,
      fullMatrixUnitFamily_eq_matrixUnitBohrFamily]
  have hdll (t : ℝ) : physicalDllPlainEnergy H hH β A
        (physicalRealTimeEvolution H hH (-t) X) =
      (∑ p, (dllGaussianPlainForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2))
        (bohrEvolution hH.eigenvalues (-t) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X))).re) := by
    unfold physicalDllPlainEnergy
    simp_rw [dllGaussianPlainForm_hermPhysicalBohrFamily,
      hermEnergyCoordinates_physicalRealTimeEvolution,
      hermPhysicalBohrFrequencies_eq_matrixUnitBohrFrequencies,
      fullMatrixUnitFamily_eq_matrixUnitBohrFamily]
  rw [hlhs, hsum]
  have key : (fun t : ℝ => ∑ p, (dllGaussianPlainForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2))
        (bohrEvolution hH.eigenvalues (-t) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X))).re) =
      (fun t : ℝ => physicalDllPlainEnergy H hH β A
        (physicalRealTimeEvolution H hH (-t) X)) := by
    funext t
    exact (hdll t).symm
  rw [key]

/-- The Gaussian frame is a positive probability frame, so the complete CKG
plain energy is nonnegative for every real temperature parameter. -/
theorem physicalCkgPlainEnergy_nonneg_frame [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) :
    0 ≤ physicalCkgPlainEnergy H hH β A X := by
  rw [physicalCkgPlainEnergy_eq_gaussianAverage_dllPlainEvolved]
  exact mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le
    (integral_nonneg fun t => physicalDllPlainEnergy_nonneg H hH β A _)

end GaussianFrame

/-! ### Transfer of one fixed-time complete-proposal comparison -/

section TimeComparisonTransfer

variable {D : ℕ} {P : Type*} [Fintype P]
variable {J : P → Type*} [∀ p, Fintype (J p)]

/-- The positive exact Gaussian frame transfers a complete-proposal DLL plain
comparison at one fixed time to the CKG plain form at the same time. The
hypothesis is only for the total proposal sum, never per proposal. -/
theorem ckgSourcePlainForm_time_comparison_of_dllGaussian_time_comparison
    (lam : Fin D → ℝ) (β c : ℝ) (row col : (p : P) → J p → Fin D)
    (coeff : (p : P) → J p → ℂ) (t : ℝ)
    (hcmp : ∀ Y : Operator D,
      (∑ p, (dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p))
        (bohrEvolution lam (-t) Y)).re) ≤
      c * ∑ p, (dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p)) Y).re)
    (X : Operator D) :
    (∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p))
      (bohrEvolution lam (-t) X)).re) ≤
    c * ∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p)) X).re := by
  classical
  have h0 : Integrable (fun s => ∑ p,
      (dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p))
        (bohrEvolution lam (-s) X)).re) (ckgPhaseMeasure β) :=
    integrable_finsetSum _ fun p _ =>
      (dllGaussianPlainForm_matrixUnits_evolved_integrable
        lam β (row p) (col p) (coeff p) X).re
  have ht : Integrable (fun s => ∑ p,
      (dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p))
        (bohrEvolution lam (-s) (bohrEvolution lam (-t) X))).re) (ckgPhaseMeasure β) :=
    integrable_finsetSum _ fun p _ =>
      (dllGaussianPlainForm_matrixUnits_evolved_integrable
        lam β (row p) (col p) (coeff p) (bohrEvolution lam (-t) X)).re
  have hpt : ∀ s : ℝ, (∑ p,
      (dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p))
        (bohrEvolution lam (-s) (bohrEvolution lam (-t) X))).re) ≤
      c * ∑ p, (dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p))
        (bohrEvolution lam (-s) X)).re := by
    intro s
    rw [bohrEvolution_comm]
    exact hcmp (bohrEvolution lam (-s) X)
  have havg : (∫ s, (∑ p,
        (dllGaussianPlainForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-s) (bohrEvolution lam (-t) X))).re)
        ∂ckgPhaseMeasure β) ≤
      c * ∫ s, (∑ p,
        (dllGaussianPlainForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-s) X)).re) ∂ckgPhaseMeasure β := by
    rw [← integral_const_mul]
    exact integral_mono ht (h0.const_mul c) hpt
  rw [sum_ckgSourcePlainForm_matrixUnits_re_eq_evolvedGaussianAverage lam β row col coeff
      (bohrEvolution lam (-t) X),
    sum_ckgSourcePlainForm_matrixUnits_re_eq_evolvedGaussianAverage lam β row col coeff X]
  calc
    _ ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (c * ∫ s, (∑ p,
        (dllGaussianPlainForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-s) X)).re) ∂ckgPhaseMeasure β) :=
      mul_le_mul_of_nonneg_left havg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le
    _ = _ := by ring

end TimeComparisonTransfer

/-! ### The CKG time/plain comparison inherits the DLL time/plain constant -/

section PhysicalTimeTransfer

variable {D : ℕ} {P : Type*} [Fintype P]

/-- At one fixed time, a complete-proposal DLL plain comparison at the
same-H evolved input is inherited by the CKG time/plain pair with the same
constant, through the positive exact Gaussian frame. -/
theorem physicalCkgTimePlainEnergy_comparison_of_dllTimePlainEnergy [NeZero D]
    (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (t c : ℝ)
    (hcmp : ∀ Y : Operator D,
      physicalDllPlainEnergy H hH β A (physicalRealTimeEvolution H hH (-t) Y) ≤
        c * physicalDllPlainEnergy H hH β A Y)
    (X : Operator D) :
    physicalCkgTimePlainEnergy H hH β t A X ≤ c * physicalCkgPlainEnergy H hH β A X := by
  classical
  have hdiag : ∀ Y : Operator D,
      (∑ p, (dllGaussianPlainForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2))
        (bohrEvolution hH.eigenvalues (-t) Y)).re) ≤
      c * ∑ p, (dllGaussianPlainForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2)) Y).re := by
    intro Y
    have h := hcmp (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH Y)
    dsimp only [physicalDllPlainEnergy] at h
    simp_rw [dllGaussianPlainForm_hermPhysicalBohrFamily,
      hermEnergyCoordinates_physicalRealTimeEvolution, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergy_physical_inverse,
      hermPhysicalBohrFrequencies_eq_matrixUnitBohrFrequencies,
      fullMatrixUnitFamily_eq_matrixUnitBohrFamily] at h
    exact h
  have h := ckgSourcePlainForm_time_comparison_of_dllGaussian_time_comparison
    (P := P) (J := fun _ => Fin D × Fin D) hH.eigenvalues β c
    (fun _ => Prod.fst) (fun _ => Prod.snd)
    (fun p a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2) t hdiag
    (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X)
  rw [physicalCkgTimePlainEnergy_eq_evolved]
  have hL : physicalCkgPlainEnergy H hH β A (physicalRealTimeEvolution H hH (-t) X) =
      (∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2))
        (bohrEvolution hH.eigenvalues (-t) (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X))).re) := by
    unfold physicalCkgPlainEnergy
    simp_rw [ckgSourcePlainForm_hermPhysicalBohrFamily,
      hermEnergyCoordinates_physicalRealTimeEvolution,
      hermPhysicalBohrFrequencies_eq_matrixUnitBohrFrequencies,
      fullMatrixUnitFamily_eq_matrixUnitBohrFamily]
  have hR : physicalCkgPlainEnergy H hH β A X =
      (∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2))
        (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X)).re) := by
    unfold physicalCkgPlainEnergy
    simp_rw [ckgSourcePlainForm_hermPhysicalBohrFamily,
      hermPhysicalBohrFrequencies_eq_matrixUnitBohrFrequencies,
      fullMatrixUnitFamily_eq_matrixUnitBohrFamily]
  rw [hL, hR]
  exact h

end PhysicalTimeTransfer

/-! ### The noncommuting centered model, on actual finite node weights -/

section NoncommutingNodes

variable {n : ℕ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]

/-- CKG time/plain inherits the centered DLL time/plain comparison with the
same constant, for the original `w`, `J`, total Hamiltonian, support, local
strength, `x < 2` and centered error below one. -/
theorem physicalCkgTimePlainEnergy_le_noncommuting_centered
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgTimePlainEnergy (pauliProductHamiltonian w J) hH β t
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
          Real.exp (2 * noncommutingPauliSharpRate β K k * |t|)) ) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ) < 1) (one_lt_localPauliDimension hn))
  refine physicalCkgTimePlainEnergy_comparison_of_dllTimePlainEnergy
    (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) t _ ?_ X
  intro Y
  have h := physicalDllTimePlainEnergy_le_noncommuting_centered
    hn w J hH β K hK0 k hk1 hk hK hrad heta t Y
  rwa [physicalDllTimePlainEnergy_eq_evolved] at h

/-- Summing the actual positive finite node weights: the complete node energy
is at most the weighted factor times the complete CKG plain energy. -/
theorem physicalCkgNodeEnergy_le_noncommuting_centered
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        weights times X ≤
      (∑ i, weights i *
        ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
            Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|)))) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ) < 1) (one_lt_localPauliDimension hn))
  have hterm (i : ξ) :
      physicalCkgTimePlainEnergy (pauliProductHamiltonian w J) hH β (times i)
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
            Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|))) *
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
    physicalCkgTimePlainEnergy_le_noncommuting_centered
      hn w J hH β K hK0 k hk1 hk hK hrad heta (times i) X
  have hsum : (∑ i, weights i *
        (((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
            Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|))) *
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)) =
      (∑ i, weights i *
        ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
            Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|)))) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hle : physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X ≤
      ∑ i, weights i *
        (((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
            Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|))) *
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) := by
    unfold physicalCkgNodeEnergy
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (hw i)
  exact hle.trans (le_of_eq hsum)

/-- The actual minimum positive node gap of a probability-weighted
nonnegative finite rule is at most the same weighted factor times the actual
plain positive gap. No gap premise is assumed. -/
theorem physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (hmass : ∑ i, weights i = 1) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights times ≤
      (∑ i, weights i *
        ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
            Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|)))) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hpos := positive_weight_of_mass_one weights hmass
  have hCpos : ∀ j : ξ,
      0 < (((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
          Real.exp (2 * noncommutingPauliSharpRate β K k * |times j|)) := by
    intro j
    have hnum : 0 < 1 + etaCentered β (noncommutingPauliSharpRate β K k) := by
      linarith [etaCentered_nonneg β (noncommutingPauliSharpRate β K k)]
    have hden : 0 < 1 - etaCentered β (noncommutingPauliSharpRate β K k) := by linarith
    exact mul_pos (pow_pos (div_pos hnum hden) 2) (Real.exp_pos _)
  obtain ⟨i, hi⟩ := hpos
  have hc : 0 < ∑ j, weights j *
      ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
          Real.exp (2 * noncommutingPauliSharpRate β K k * |times j|))) := by
    have hle := Finset.single_le_sum
      (fun j _ => mul_nonneg (hw j) (le_of_lt (hCpos j))) (Finset.mem_univ i)
    exact lt_of_lt_of_le (mul_pos hi (hCpos i)) hle
  exact physicalLocalPauliCkgNodePositiveGap_le_of_energy_comparison
    hn (pauliProductHamiltonian w J) hH hβ weights times hw
    (positive_weight_of_mass_one weights hmass) _ hc
    (fun X => physicalCkgNodeEnergy_le_noncommuting_centered
      hn w J hH β K hK0 k hk1 hk hK hrad heta weights times hw X)

/-! ### The explicit one-eighth original-model endpoint -/

/-- On `|β| * k * K <= 1/8` the centered ratio is at most `19 / 17`. -/
theorem noncommutingCenteredTimeRatio_le_one_eighteenth
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ)) :
    ((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
      (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 ≤ (19 / 17 : ℝ) ^ 2 := by
  have hη0 : 0 ≤ etaCentered β (noncommutingPauliSharpRate β K k) :=
    etaCentered_nonneg β (noncommutingPauliSharpRate β K k)
  have hη : etaCentered β (noncommutingPauliSharpRate β K k) ≤ (1 / 18 : ℝ) :=
    etaCentered_noncommuting_le_one_eighteenth β K hK0 k hsmall
  have hd : 0 < 1 - etaCentered β (noncommutingPauliSharpRate β K k) := by linarith
  have hr : (1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
      (1 - etaCentered β (noncommutingPauliSharpRate β K k)) ≤ (19 / 17 : ℝ) := by
    apply (div_le_iff₀ hd).mpr
    nlinarith
  have hr0 : 0 ≤ (1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
      (1 - etaCentered β (noncommutingPauliSharpRate β K k)) :=
    div_nonneg (by linarith) hd.le
  exact pow_le_pow_left₀ hr0 hr 2

/-- Explicit complete node energy comparison on `x <= 1/8`, with coefficient
`(19 / 17) ^ 2 * ∑ i, weights i * exp (2 * κ * |times i|)`. The radius, the
centered error and the ratio bounds are all derived from `x <= 1/8`. -/
theorem physicalCkgNodeEnergy_le_noncommuting_centered_oneEighth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ))
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        weights times X ≤
      (((19 / 17 : ℝ) ^ 2) *
        ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|)) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ) < 1) (one_lt_localPauliDimension hn))
  have hrad : |β| * (k : ℝ) * K < 2 := by linarith
  have heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1 := by
    have h := etaCentered_noncommuting_le_one_eighteenth β K hK0 k hsmall
    linarith
  have hgen := physicalCkgNodeEnergy_le_noncommuting_centered
    hn w J hH β K hK0 k hk1 hk hK hrad heta weights times hw X
  have hE : 0 ≤ physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
    physicalCkgPlainEnergy_nonneg (pauliProductHamiltonian w J) hH hβ
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have hR := noncommutingCenteredTimeRatio_le_one_eighteenth β K hK0 k hsmall
  have hcoef : (∑ i, weights i *
        ((((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
            Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|)))) ≤
      ((19 / 17 : ℝ) ^ 2) *
        ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := mul_le_mul_of_nonneg_right hR
      (le_of_lt (Real.exp_pos (2 * noncommutingPauliSharpRate β K k * |times i|)))
    have h2 := mul_le_mul_of_nonneg_left h1 (hw i)
    exact h2.trans (le_of_eq (by ring))
  exact hgen.trans (mul_le_mul_of_nonneg_right hcoef hE)

/-- Explicit actual node gap comparison on `x <= 1/8`, for probability
nonnegative weights, with the same `(19 / 17) ^ 2` coefficient and no
comparison, matrix bound, or gap premise. -/
theorem physicalLocalPauliCkgNodePositiveGap_le_noncommuting_centered_oneEighth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ))
    (weights times : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (hmass : ∑ i, weights i = 1) :
    physicalLocalPauliCkgNodePositiveGap n (pauliProductHamiltonian w J) hH β
        weights times ≤
      (((19 / 17 : ℝ) ^ 2) *
        ∑ i, weights i * Real.exp (2 * noncommutingPauliSharpRate β K k * |times i|)) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hrad : |β| * (k : ℝ) * K < 2 := by linarith
  have heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1 := by
    have h := etaCentered_noncommuting_le_one_eighteenth β K hK0 k hsmall
    linarith
  have hpos := positive_weight_of_mass_one weights hmass
  obtain ⟨i, hi⟩ := hpos
  have hEpos : ∀ j : ξ,
      0 < Real.exp (2 * noncommutingPauliSharpRate β K k * |times j|) := fun _ =>
    Real.exp_pos _
  have hc : 0 < ((19 / 17 : ℝ) ^ 2) *
      ∑ j, weights j * Real.exp (2 * noncommutingPauliSharpRate β K k * |times j|) := by
    have hle := Finset.single_le_sum
      (fun j _ => mul_nonneg (hw j) (le_of_lt (hEpos j))) (Finset.mem_univ i)
    exact mul_pos (by norm_num) (lt_of_lt_of_le (mul_pos hi (hEpos i)) hle)
  refine physicalLocalPauliCkgNodePositiveGap_le_of_energy_comparison
    hn (pauliProductHamiltonian w J) hH hβ weights times hw
    (positive_weight_of_mass_one weights hmass) _ hc ?_
  intro X
  exact physicalCkgNodeEnergy_le_noncommuting_centered_oneEighth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall weights times hw X

end NoncommutingNodes

end QuantumAlgorithmResearch.GibbsParentHamiltonian

import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentTimeDeviation
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechEvenComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Two-sided even-time control of the complete physical source

The lower time estimate is integrated against the same original sech density.
Together with the certified upper estimate it bounds the absolute deviation
from the plain complete source. No small-scale assumption is needed for the
energy statements, including zero incidence.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P : Type*} [Fintype P]

/-- The lower even-time integration bridge uses an exact moment, with arbitrary scalar coefficients. -/
theorem physicalDllDampedEnergy_ge_of_evenTimeQuadratic
    {β : ℝ} (hβ : 0 < β)
    (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D)
    (a b : ℝ)
    (htime : ∀ t : ℝ, ∀ X : Operator D,
      (a + b * t ^ 2) * physicalDllPlainEnergy H hH β A X ≤
        (physicalDllTimePlainEnergy H hH β t A X +
          physicalDllTimePlainEnergy H hH β (-t) A X) / 2)
    (X : Operator D) :
    (a + b * (β ^ 2 / 16)) * physicalDllPlainEnergy H hH β A X ≤
      physicalDllDampedEnergy H hH β A X := by
  rw [physicalDllDampedEnergy_eq_sechEvenAverage hβ H hH A X]
  calc
    _ = ∫ t : ℝ, (2 * sechTimeDensity β t) *
        (a + b * t ^ 2) * physicalDllPlainEnergy H hH β A X := by
      rw [integral_sechTime_quadratic hβ (sechTime_secondMoment_integrable hβ),
        integral_sechTime_secondMoment_eq hβ]
    _ ≤ _ := by
      apply integral_mono
        (sechTime_quadratic_integrable hβ (sechTime_secondMoment_integrable hβ) a b _)
        (sechTime_evenAverage_integrable β (fun t => physicalDllTimePlainEnergy H hH β t A X)
          (physicalDllTimePlainEnergy_sech_integrable hβ H hH A X))
      intro t
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (htime t X)
        (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)

section LowerGaussianTransfer

variable {J : P → Type*} [∀ p, Fintype (J p)]

/-- The complete-proposal Gaussian transfer also preserves a lower comparison. -/
theorem ckgSource_lower_comparison_of_dllGaussian_complete_proposal_comparison
    (lam : Fin D → ℝ) (β c : ℝ) (row col : (p : P) → J p → Fin D)
    (coeff : (p : P) → J p → ℂ)
    (hcmp : ∀ Y : Operator D,
      c * (∑ p, (dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p)) Y).re) ≤
      ∑ p, (dllGaussianDampedForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p)) Y).re)
    (X : Operator D) :
    c * (∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p)) X).re) ≤
    ∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p)) X).re := by
  classical
  let f0 : ℝ → ℝ := fun t => ∑ p,
    (dllGaussianPlainForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p))
      (bohrEvolution lam (-t) X)).re
  let fg : ℝ → ℝ := fun t => ∑ p,
    (dllGaussianDampedForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p))
      (bohrEvolution lam (-t) X)).re
  have h0 : Integrable f0 (ckgPhaseMeasure β) := by
    dsimp [f0]
    exact integrable_finsetSum _ fun p _ =>
      (dllGaussianPlainForm_matrixUnits_evolved_integrable
        lam β (row p) (col p) (coeff p) X).re
  have hg : Integrable fg (ckgPhaseMeasure β) := by
    dsimp [fg]
    exact integrable_finsetSum _ fun p _ =>
      (dllGaussianDampedForm_matrixUnits_evolved_integrable
        lam β (row p) (col p) (coeff p) X).re
  have havg : c * (∫ t, f0 t ∂ckgPhaseMeasure β) ≤
      ∫ t, fg t ∂ckgPhaseMeasure β := by
    rw [← integral_const_mul]
    apply integral_mono (h0.const_mul c) hg
    exact fun t => hcmp (bohrEvolution lam (-t) X)
  rw [sum_ckgSourcePlainForm_matrixUnits_re_eq_evolvedGaussianAverage,
    sum_ckgSourceDampedForm_matrixUnits_re_eq_evolvedGaussianAverage]
  change c * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ t, f0 t ∂ckgPhaseMeasure β) ≤
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (∫ t, fg t ∂ckgPhaseMeasure β)
  calc
    _ = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (c * ∫ t, f0 t ∂ckgPhaseMeasure β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left havg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le

end LowerGaussianTransfer

/-- The lower Gaussian comparison is transported back to the same physical operator space. -/
theorem physicalCkg_lower_comparison_of_physicalDll_lower_comparison [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β c : ℝ) (A : P → Operator D)
    (hcmp : ∀ Y : Operator D,
      c * physicalDllPlainEnergy H hH β A Y ≤ physicalDllDampedEnergy H hH β A Y)
    (X : Operator D) :
    c * physicalCkgPlainEnergy H hH β A X ≤ physicalCkgDampedEnergy H hH β A X := by
  classical
  have hdiag : ∀ Y : Operator D,
      c * (∑ p, (dllGaussianPlainForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2)) Y).re) ≤
      ∑ p, (dllGaussianDampedForm β (gibbsDiag hH.eigenvalues β)
        (matrixUnitBohrFrequencies hH.eigenvalues Prod.fst Prod.snd)
        (matrixUnitBohrFamily Prod.fst Prod.snd
          (fun a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2)) Y).re := by
    intro Y
    have h := hcmp (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH Y)
    dsimp only [physicalDllDampedEnergy, physicalDllPlainEnergy] at h
    simp_rw [dllGaussianDampedForm_hermPhysicalBohrFamily,
      dllGaussianPlainForm_hermPhysicalBohrFamily, Qatlib.Concepts.GibbsSource.SourceForms.hermEnergy_physical_inverse] at h
    exact h
  have h := ckgSource_lower_comparison_of_dllGaussian_complete_proposal_comparison
    (P := P) (J := fun _ => Fin D × Fin D) hH.eigenvalues β c
    (fun _ => Prod.fst) (fun _ => Prod.snd)
    (fun p a => Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (A p) a.1 a.2)
    hdiag (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X)
  unfold physicalCkgDampedEnergy physicalCkgPlainEnergy
  simp_rw [ckgSourceDampedForm_hermPhysicalBohrFamily,
    ckgSourcePlainForm_hermPhysicalBohrFamily]
  exact h

theorem physicalLocalPauliDll_comparison_even_lower_of_incidence
    {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (K L : ℝ) (hL : 0 ≤ L)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - sechComparisonScale β K L ^ 2) *
        physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have h := physicalDllDampedEnergy_ge_of_evenTimeQuadratic hβ H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    1 (-(4 * Real.exp (|β| * K / 2) ^ 2 * L * incidentGaussianRecoveryConstant β K ^ 2))
    (by
      intro t Z
      convert physicalDllTimePlainEnergy_even_ge_of_incidence hn H hH β K L hL
        hcomm hK hinc t Z using 1 ; ring) X
  rw [sechComparisonScale_sq β K L hL]
  convert h using 1 ; ring

theorem physicalLocalPauliDll_deviation_even_of_incidence
    {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (K L : ℝ) (hL : 0 ≤ L)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      sechComparisonScale β K L ^ 2 *
        physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have hl := physicalLocalPauliDll_comparison_even_lower_of_incidence
    hn hβ H hH K L hL hcomm hK hinc X
  have hu := physicalLocalPauliDll_comparison_even_of_incidence
    hn hβ H hH K L hL hcomm hK hinc X
  simp only [sechEvenComparisonConstant] at hu
  rw [abs_le]
  constructor <;> nlinarith

theorem physicalLocalPauliCkg_comparison_even_lower_of_incidence
    {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (K L : ℝ) (hL : 0 ≤ L)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - sechComparisonScale β K L ^ 2) *
        physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalCkg_lower_comparison_of_physicalDll_lower_comparison H hH β _ _ _ X
  intro Y
  exact physicalLocalPauliDll_comparison_even_lower_of_incidence
    hn hβ H hH K L hL hcomm hK hinc Y

theorem physicalLocalPauliCkg_deviation_even_of_incidence
    {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (K L : ℝ) (hL : 0 ≤ L)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      sechComparisonScale β K L ^ 2 *
        physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have hl := physicalLocalPauliCkg_comparison_even_lower_of_incidence
    hn hβ H hH K L hL hcomm hK hinc X
  have hu := physicalLocalPauliCkg_comparison_even_of_incidence
    hn hβ H hH K L hL hcomm hK hinc X
  simp only [sechEvenComparisonConstant] at hu
  rw [abs_le]
  constructor <;> nlinarith

end QuantumAlgorithmResearch.GibbsParentHamiltonian

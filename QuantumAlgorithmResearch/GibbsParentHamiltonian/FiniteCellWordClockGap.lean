import QuantumAlgorithmResearch.GibbsParentHamiltonian.DiagonalCellWordCertificate
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalTimeAverageGapLower
import QuantumAlgorithmResearch.GibbsParentHamiltonian.DllCertifiedNodeSpectrum
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-!
# Positive DLL time averaging from literal finite-word certificates

A word certificate provides the true plain form gap directly. Averaging
same-H real-time conjugates against the exact mass-one sech density therefore
gives a lower bound on the actual damped gap, without an all-input comparison
premise. Arbitrary finite nonnegative outer clocks preserve the same form
bound multiplied by their total mass; positive total mass gives a nonempty
actual spectrum and a genuine minimum-positive-gap bound. The original DLL
half mass remains inside each time-plain energy. The diagonal-cell
construction supplies unconditional consumers within that structural family.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {A : Type*} [Fintype A]

/-- The complete original damped DLL parent has at least the actual plain gap
as a form bound. The only recovery input is the literal finite-word data. -/
theorem FiniteCellPauliWordCertificate.damped_form_gap
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A) (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliDllPlainPositiveGap n H hH β) := by
  intro X
  have hcoerc := C.actual_form_gap hn
  have hint := physicalDllTimePlainEnergy_sech_integrable hβ H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have hintc : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) *
      (physicalLocalPauliDllPlainPositiveGap n H hH β *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X)) := by
    have h := (sechTimeDensity_integrable hβ).const_mul
      (2 * (physicalLocalPauliDllPlainPositiveGap n H hH β *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X))
    convert h using 1
    funext t
    ring
  rw [physicalDllDampedEnergy_eq_sechAverage hβ H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X]
  calc
    (∫ t : ℝ, (2 * sechTimeDensity β t) *
        physicalDllTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) ≥
        ∫ t : ℝ, (2 * sechTimeDensity β t) *
          (physicalLocalPauliDllPlainPositiveGap n H hH β *
            Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X) := by
      apply integral_mono hintc hint
      intro t
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sechTimeDensity_pos hβ t).le)
      rw [physicalDllTimePlainEnergy_eq_evolved H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X,
        ← hsVar_physicalRealTimeEvolution_gibbs_nodes H hH β (-t) X]
      exact hcoerc _
    _ = physicalLocalPauliDllPlainPositiveGap n H hH β *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X := by
      rw [integral_mul_const, integral_two_mul_sechTimeDensity hβ, one_mul]

/-- A comparison of genuine attained smallest positive spectra. No Loewner
order or external all-input energy comparison is assumed. -/
theorem FiniteCellPauliWordCertificate.plain_gap_le_damped_gap
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A) (hβ : 0 < β) :
    physicalLocalPauliDllPlainPositiveGap n H hH β ≤
      physicalLocalPauliDllDampedPositiveGap n H hH β := by
  have hgap := C.damped_form_gap hn hβ
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _
    (physicalLocalPauliDllDamped_positiveSpectrum_nonempty hn H hH hβ) _
  intro i hi
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
    (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalDllDampedEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalDllDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ _ hgap (ne_of_gt hi) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i)
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i


/-- The outer finite clock has arbitrary nonnegative mass. The DLL half mass
is already present inside each time-plain energy and is not applied twice. -/
theorem FiniteCellPauliWordCertificate.nodes_form_gap
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    {ι : Type*} [Fintype ι] (weights times : ι → ℝ) (hw : ∀ i, 0 ≤ weights i) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (CFC.sqrt (hermGibbs H hH β))
      ((∑ i, weights i) * physicalLocalPauliDllPlainPositiveGap n H hH β) := by
  intro X
  rw [mul_assoc, Finset.sum_mul]
  unfold physicalDllNodeEnergy
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  rw [physicalDllTimePlainEnergy_eq_evolved H hH β (times i) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X,
    ← hsVar_physicalRealTimeEvolution_gibbs_nodes H hH β (-(times i)) X]
  exact C.actual_form_gap hn _

/-- Positive total outer mass ensures an actual positive node eigenvalue.
The proof tests the derived form gap on an original plain gap eigenoperator. -/
theorem FiniteCellPauliWordCertificate.nodes_positiveSpectrum_nonempty
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    {ι : Type*} [Fintype ι] (weights times : ι → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (hm : 0 < ∑ i, weights i) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum
      (physicalDllNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (physicalDllNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        weights times)).Nonempty := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _ _
    (physicalDllNodeParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times hw)
  intro hz
  obtain ⟨i, hi, _⟩ := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained _ _ (C.positiveSpectrum_nonempty hn)
  let Y := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i
  have horth : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y = 0 :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_kernel_eigenvector_eq_zero _
      (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      _ _ (physicalDllPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (by exact_mod_cast ne_of_gt hi)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i)
  have hunit : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y = 1 := sourceEigenoperator_hsInner_self _ _ i
  have h := C.nodes_form_gap hn weights times hw Y
  rw [physicalDllNodeEnergy_eq_parentOp, hz, LinearMap.zero_apply] at h
  have hv : Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) Y = 1 := by
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar, hunit, Complex.one_re, horth, Complex.normSq_zero, zero_div, sub_zero]
  rw [hv, mul_one] at h
  have h0 : (∑ i, weights i) * physicalLocalPauliDllPlainPositiveGap n H hH β ≤ 0 := by
    simpa only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] using h
  exact (not_le_of_gt (mul_pos hm (C.actual_positive_gap hn))) h0

/-- Actual minimum positive gaps for every finite nonnegative clock of positive
outer mass. There is no quadrature-error, frequency-inverse, or temperature premise. -/
theorem FiniteCellPauliWordCertificate.mass_mul_plain_gap_le_nodes_gap
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    {ι : Type*} [Fintype ι] (weights times : ι → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (hm : 0 < ∑ i, weights i) :
    (∑ i, weights i) * physicalLocalPauliDllPlainPositiveGap n H hH β ≤
      physicalLocalPauliDllNodePositiveGap n H hH β weights times := by
  have hgap := C.nodes_form_gap hn weights times hw
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _
    (C.nodes_positiveSpectrum_nonempty hn weights times hw hm) _
  intro i hi
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
    (physicalDllNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    _ (physicalDllNodeEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    _ (physicalDllNodeParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
    _ _ hgap (ne_of_gt hi) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i)
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i

/-- A probability outer clock preserves the original plain actual gap. -/
theorem FiniteCellPauliWordCertificate.plain_gap_le_probability_nodes_gap
    (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    {ι : Type*} [Fintype ι] (weights times : ι → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (hm : ∑ i, weights i = 1) :
    physicalLocalPauliDllPlainPositiveGap n H hH β ≤
      physicalLocalPauliDllNodePositiveGap n H hH β weights times := by
  simpa only [hm, one_mul] using C.mass_mul_plain_gap_le_nodes_gap hn weights times hw
    (by rw [hm]; exact zero_lt_one)

namespace DiagonalCell

theorem actual_damped_gap_floor (E : Fin 4 → ℝ) {β : ℝ} (hβ : 0 < β) :
    Real.exp (-2*(|β| * energyWidth E) - (|β| * energyWidth E)^2/4)/36 ≤
      physicalLocalPauliDllDampedPositiveGap 2 (hamiltonian E) (hermitian E) β :=
  (actual_gap_floor E β).trans ((certificate E β).plain_gap_le_damped_gap (by decide) hβ)

theorem diagonal_actual_damped_gap_floor (H : Operator D) (hH : H.IsHermitian)
    (hd : H.IsDiag) {β : ℝ} (hβ : 0 < β) :
    Real.exp (-2*(|β| * energyWidth (inputEnergies H)) -
      (|β| * energyWidth (inputEnergies H))^2/4)/36 ≤
      physicalLocalPauliDllDampedPositiveGap 2 H hH β :=
  (diagonal_actual_gap_floor H hH hd β).trans
    ((certificateOfDiagonal H hH hd β).plain_gap_le_damped_gap (by decide) hβ)


/-- The constructed diagonal cell has the same explicit floor for every finite
probability clock, including one atom, repeated times, and zero-weight nodes. -/
theorem diagonal_actual_probability_nodes_gap_floor
    (H : Operator D) (hH : H.IsHermitian) (hd : H.IsDiag) (β : ℝ)
    {ι : Type*} [Fintype ι] (weights times : ι → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (hm : ∑ i, weights i = 1) :
    Real.exp (-2*(|β| * energyWidth (inputEnergies H)) -
      (|β| * energyWidth (inputEnergies H))^2/4)/36 ≤
      physicalLocalPauliDllNodePositiveGap 2 H hH β weights times :=
  (diagonal_actual_gap_floor H hH hd β).trans
    ((certificateOfDiagonal H hH hd β).plain_gap_le_probability_nodes_gap
      (by decide) weights times hw hm)

end DiagonalCell

#print axioms FiniteCellPauliWordCertificate.nodes_positiveSpectrum_nonempty
#print axioms FiniteCellPauliWordCertificate.mass_mul_plain_gap_le_nodes_gap
#print axioms DiagonalCell.diagonal_actual_probability_nodes_gap_floor
#print axioms FiniteCellPauliWordCertificate.damped_form_gap
#print axioms FiniteCellPauliWordCertificate.plain_gap_le_damped_gap
#print axioms DiagonalCell.diagonal_actual_damped_gap_floor

end QuantumAlgorithmResearch.GibbsParentHamiltonian

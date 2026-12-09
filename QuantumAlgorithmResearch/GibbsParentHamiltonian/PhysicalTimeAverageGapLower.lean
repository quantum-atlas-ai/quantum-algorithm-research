import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveTimeCkgNodes
import QuantumAlgorithmResearch.GibbsParentHamiltonian.CkgDampedKernel
import QuantumAlgorithmResearch.GibbsParentHamiltonian.DllDampedGapGeneral
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-!
# Actual spectral lower comparison via the normalized positive sech average

For arbitrary Hermitian `H`, positive site number and positive inverse
temperature, the complete normalized local-Pauli CKG damped energy is an
exact average of plain energies at same-`H` evolved inputs, against the
original density `2 * sechTimeDensity` of exact total mass `1`. Each
averaged plain energy is coercive by its own actual minimum positive
spectrum, and the Gibbs HS variance is invariant under the real-time
evolution. Integrating the pointwise estimate therefore exhibits the
actual plain gap as a form-gap lower bound for the damped parent, and the
damped parent's genuine minimum positive spectrum bounds every such form
bound from below. No Loewner comparison of the two parents is used or
implied, and no external gap, commutation or phase-kernel hypothesis
enters the CKG statement.

The analogous DLL lower comparison is proved under exactly one premise:
the complete all-input energy comparison `E_g ≤ c * E_0` with arbitrary
real `c` (the comparison itself internally forces `c > 0`). The plain
DLL coercivity consumed here is the already proved conditional form-gap
from `DllDampedGapGeneral`; the plain variance invariance is the same
node theorem as for CKG. At zero sites nothing is claimed.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P : Type*} [Fintype P]

/-! ## The CKG time average with the exact mass-one density -/

/-- The complete CKG proposal sum is integrable against the normalized
positive sech density, before any comparison is invoked. -/
theorem physicalCkgTimePlainEnergy_sech_integrable {β : ℝ} (hβ : 0 < β)
    (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D) (X : Operator D) :
    Integrable (fun t : ℝ => (2 * sechTimeDensity β t) *
      physicalCkgTimePlainEnergy H hH β t A X) :=
  sum_wplainForm_sechPhased_re_integrable hβ
    (fun (_ : P) a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (hermPhysicalBohrFrequencies H hH a)
      (hermPhysicalBohrFrequencies H hH b))
    (hermGibbs H hH β) (fun _ => hermPhysicalBohrFrequencies H hH)
    (fun p => hermPhysicalBohrFamily H hH (A p)) X

/-- The complete physical CKG damped energy is the exact average of its own
time-node energies under the density of mass `1`. -/
theorem physicalCkgDampedEnergy_eq_timePlainAverage {β : ℝ} (hβ : 0 < β)
    (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X = ∫ t : ℝ, (2 * sechTimeDensity β t) *
      physicalCkgTimePlainEnergy H hH β t A X := by
  rw [physicalCkgDampedEnergy_eq_sechAverage hβ H hH A X]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => rfl)

/-! ## The unconditional CKG lower comparison -/

/-- Integrating pointwise plain coercivity on the same-`H` evolved input,
with the invariant Gibbs variance and the exact mass-one density, exhibits
the actual plain minimum positive gap as a damped form-gap bound. -/
theorem physicalLocalPauliCkgDampedEnergy_formGap_ge_plainGap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliCkgPlainPositiveGap n H hH β) := by
  intro X
  have hcoerc := physicalLocalPauliCkgPlainPositiveGap_formGap hn H hH hβ
  have hint := physicalCkgTimePlainEnergy_sech_integrable hβ H hH
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have hintc : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) *
      (physicalLocalPauliCkgPlainPositiveGap n H hH β *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X)) := by
    have h := (sechTimeDensity_integrable hβ).const_mul
      (2 * (physicalLocalPauliCkgPlainPositiveGap n H hH β *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X))
    convert h using 1
    funext t
    ring
  rw [physicalCkgDampedEnergy_eq_timePlainAverage hβ H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X]
  calc
    (∫ t : ℝ, (2 * sechTimeDensity β t) *
        physicalCkgTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) ≥
        ∫ t : ℝ, (2 * sechTimeDensity β t) *
          (physicalLocalPauliCkgPlainPositiveGap n H hH β *
            Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X) := by
      apply integral_mono hintc hint
      intro t
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sechTimeDensity_pos hβ t).le)
      rw [physicalCkgTimePlainEnergy_eq_evolved H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X,
        ← hsVar_physicalRealTimeEvolution_gibbs_nodes H hH β (-t) X]
      exact hcoerc _
    _ = physicalLocalPauliCkgPlainPositiveGap n H hH β *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X := by
      rw [integral_mul_const, integral_two_mul_sechTimeDensity hβ, one_mul]

/-- Actual minimum positive spectrum comparison for the original complete
normalized Pauli CKG parents: the plain gap never exceeds the damped gap.
No Loewner order, commutation, or external gap hypothesis is used. -/
theorem physicalLocalPauliCkgPlainPositiveGap_le_dampedPositiveGap {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    physicalLocalPauliCkgPlainPositiveGap n H hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n H hH β :=
  physicalLocalPauliCkgDampedPositiveGap_ge_formGap hn H hH hβ _
    (physicalLocalPauliCkgDampedEnergy_formGap_ge_plainGap hn H hH hβ)

/-! ## The conditional DLL lower comparison -/

/-- Under the complete all-input energy comparison alone, integrating the
conditional plain DLL coercivity on the same-`H` evolved input exhibits
the actual plain DLL minimum positive gap as a damped form-gap bound. The
comparison coefficient is an arbitrary real number. -/
theorem physicalLocalPauliDllDampedEnergy_formGap_ge_plainGap_of_comparison
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliDllPlainPositiveGap n H hH β) := by
  intro X
  have hcoerc := physicalLocalPauliDllPlainPositiveGap_formGap_of_comparison hn H hH hβ hcmp
  have hint := physicalDllTimePlainEnergy_sech_integrable hβ H hH
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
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
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sechTimeDensity_pos hβ t).le)
      rw [physicalDllTimePlainEnergy_eq_evolved H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X,
        ← hsVar_physicalRealTimeEvolution_gibbs_nodes H hH β (-t) X]
      exact hcoerc _
    _ = physicalLocalPauliDllPlainPositiveGap n H hH β *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X := by
      rw [integral_mul_const, integral_two_mul_sechTimeDensity hβ, one_mul]

/-- Actual DLL lower comparison `δ₀ ≤ δ_g` under just the complete all-input
energy comparison: the genuine minimum positive damped spectrum bounds the
conditional plain form-gap bound from below. The coefficient's sign is
irrelevant here; the model-level comparison itself remains a separate
obligation, and nothing is claimed at zero sites. -/
theorem physicalLocalPauliDllPlainPositiveGap_le_dampedPositiveGap_of_comparison
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliDllPlainPositiveGap n H hH β ≤
      physicalLocalPauliDllDampedPositiveGap n H hH β := by
  have hgap := physicalLocalPauliDllDampedEnergy_formGap_ge_plainGap_of_comparison
    hn H hH hβ hcmp
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _
    (physicalLocalPauliDllDamped_positiveSpectrum_nonempty hn H hH hβ) _
  intro i hi
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
    (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalDllDampedEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalDllDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ _ hgap (ne_of_gt hi) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i)
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i

end QuantumAlgorithmResearch.GibbsParentHamiltonian

import QuantumAlgorithmResearch.GibbsParentHamiltonian.OneAtomGaussianComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceNonzero
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-!
# Spectral order of the single zero-time atom

The Gaussian frame averages complete DLL forms on inputs related by unitaries
which fix the Gibbs square root and preserve Hilbert–Schmidt variance. A true
plain DLL form-gap therefore transfers with the original Gaussian mass factor
`ckgC`. The comparison is spectral; it does not assert the corresponding order
on full energy forms. On the one-tenth window all coercivity and kernel
conditions follow from the actual model.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Gaussian evolution preserves the variance of every input. The plain CKG
gap consequently dominates `ckgC` times the actual plain DLL gap whenever the
complete DLL comparison gives the latter its Gibbs-line coercivity. -/
theorem physicalLocalPauliPlainGaussianGapOrder_of_comparison
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalLocalPauliDllPlainPositiveGap n H hH β ≤
      physicalLocalPauliCkgPlainPositiveGap n H hH β ∧
    physicalLocalPauliCkgPlainPositiveGap n H hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n H hH β := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ)<1) (one_lt_localPauliDimension hn))
  refine ⟨?_, physicalLocalPauliCkgPlainPositiveGap_le_dampedPositiveGap hn H hH hβ⟩
  apply physicalLocalPauliCkgPlainPositiveGap_ge_formGap hn H hH hβ
  intro X
  let a := physicalLocalPauliDllPlainPositiveGap n H hH β *
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X
  have hplain := physicalLocalPauliDllPlainPositiveGap_formGap_of_comparison hn H hH hβ hcmp
  have hp (t : ℝ) : a ≤ physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (physicalRealTimeEvolution H hH (-t) X) := by
    have h := hplain (physicalRealTimeEvolution H hH (-t) X)
    simpa only [a, hsVar_physicalRealTimeEvolution_gibbs_nodes] using h
  have hi := integral_mono
    (integrable_const a : Integrable (fun _ : ℝ => a) (ckgPhaseMeasure β))
    (physicalDllPlainEnergy_evolved_integrable H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) hp
  have havg : a ≤ ∫ t, physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (physicalRealTimeEvolution H hH (-t) X) ∂ckgPhaseMeasure β := by
    simpa using hi
  rw [physicalCkgPlainEnergy_eq_gaussianAverage_dllPlainEvolved, mul_assoc]
  exact mul_le_mul_of_nonneg_left havg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le

/-- The spectrum of the actual one-atom parent gives exactly the weighted
plain DLL gap. Both inequalities use attained eigenvalues and their form
bounds; no unproved eigenvalue scaling rule is used. -/
theorem physicalLocalPauliDllNodePositiveGap_oneAtom_eq_of_comparison
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliDllNodePositiveGap n H hH β (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalLocalPauliDllPlainPositiveGap n H hH β := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ)<1) (one_lt_localPauliDimension hn))
  let A := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n
  let L := physicalDllNodeParentOp H hH β A (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0)
  let E := physicalDllNodeEnergy H hH β A (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0)
  let W := CFC.sqrt (hermGibbs H hH β)
  have hE (X) : E X = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy H hH β A X :=
    physicalDllNodeEnergy_oneAtom_zero H hH β A X
  have hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L :=
    physicalDllNodeParentOp_selfAdjoint H hH β A _ _
  have hr : L W = 0 := physicalDllNodeParentOp_gibbsRoot H hH β A _ _
  have hnneg (X) : 0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re :=
    physicalDllNodeParentOp_nonneg H hH β A _ _ (fun _ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le) X
  have hrepr (X) : E X = (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re :=
    physicalDllNodeEnergy_eq_parentOp H hH β A _ _ X
  have hk (X) (hX : L X = 0) : ∃ a : ℂ, X = a • W := by
    have hzero : E X = 0 := by rw [hrepr, hX]; simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
    have hp := (mul_eq_zero.mp ((hE X).symm.trans hzero)).resolve_left Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.ne'
    have hd := hcmp X
    rw [hp, mul_zero] at hd
    exact (physicalLocalPauliDllDampedEnergy_eq_zero_iff hn H hH hβ X).mp
      (le_antisymm hd (physicalDllDampedEnergy_nonneg H hH hβ A X))
  have hsp : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum L hL).Nonempty :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero L hL hnneg
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) L W hk)
  have hnf : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast E W (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL) := by
    intro X
    rw [hrepr]
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap L hL hnneg W hr hk X
  have hpf := physicalLocalPauliDllPlainPositiveGap_formGap_of_comparison hn H hH hβ hcmp
  change Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL = _
  apply le_antisymm
  · have hup := Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos (fun X => (hE X).le) hnf
    obtain ⟨i, hip, hi⟩ := physicalLocalPauliDllPlainPositiveGap_attained_of_comparison
      hn H hH hβ hcmp
    have hle : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL / Qatlib.Concepts.GibbsSource.CkgBounds.ckgC ≤ physicalLocalPauliDllPlainPositiveGap n H hH β := by
      rw [← hi]
      exact Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
        (physicalDllPlainParentOp_selfAdjoint H hH β A) _
        (physicalDllPlainEnergy_eq_parentOp H hH β A) W
        (physicalDllPlainParentOp_gibbsRoot H hH β A) _ _ hup (ne_of_gt hip) _
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i)
    exact ((div_le_iff₀ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos).mp hle).trans_eq (mul_comm _ _)
  · have hlo : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast E W (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalLocalPauliDllPlainPositiveGap n H hH β) := by
      intro X
      rw [hE, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpf X) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le
    obtain ⟨i, hip, hi⟩ := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained L hL hsp
    rw [← hi]
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap L hL E hrepr W hr _ _ hlo (ne_of_gt hip) _
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero L hL i) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply L hL i)

/-- The single atom's actual gap is its weighted bare DLL gap, and it lies
below the true damped CKG gap through the intermediate plain CKG gap. -/
theorem physicalPauliProduct_singleDllAtom_exact_gap_order_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ)) :
    physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
        (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
    physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
        (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) ≤
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
    physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hcmp (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :=
    (physicalPauliProductDllDampedEnergy_two_sided_noncommuting_even_oneTenth
      hn w J hH hβ K hK0 k hk1 hk hK hsmall X).2
  have he := physicalLocalPauliDllNodePositiveGap_oneAtom_eq_of_comparison hn _ hH hβ hcmp
  have horder := physicalLocalPauliPlainGaussianGapOrder_of_comparison hn _ hH hβ hcmp
  exact ⟨he, he.le.trans horder.1, horder.2⟩

end QuantumAlgorithmResearch.GibbsParentHamiltonian

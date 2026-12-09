import QuantumAlgorithmResearch.GibbsParentHamiltonian.DllCertifiedNodeSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechGaussianOverlap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgGapComparison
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
# A convolved DLL node rule compared with the actual damped CKG gap

The approximation hypothesis compares the DLL node form with the continuous
CKG form, including the Gibbs line. Strict relative error gives the same kernel
and transports both actual gaps. The one-tenth corollary accepts a budget in
`ckgC * E_plain_DLL` units. Its node parent uses the scaled weights themselves:
it does not rely on a separate eigenvalue-scaling convention.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D n : ℕ} {P ι ξ : Type*} [Fintype P] [Fintype ι] [Fintype ξ]

/-- Scaling the finite rule scales its full physical quadratic form. -/
theorem physicalDllNodeEnergy_scale_weights
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (c : ℝ) (q times : ξ → ℝ) (X : Operator D) :
    physicalDllNodeEnergy H hH β A (fun i => c * q i) times X =
      c * physicalDllNodeEnergy H hH β A q times X := by
  simp only [physicalDllNodeEnergy, Finset.mul_sum, mul_assoc]

/-- Actual cross-family node-gap transport. No unit mass, frequency left inverse,
or external form-gap is required. -/
theorem physicalLocalPauliDllNodePositiveGap_compare_ckgDamped_of_relativeError
    (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (weights times : ξ → ℝ)
    (hw : ∀ i, 0 ≤ weights i) {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1)
    (herr : ∀ X, |physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X -
        physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      η * physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    (1 - η) * physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
        physicalLocalPauliDllNodePositiveGap n H hH β weights times ∧
      physicalLocalPauliDllNodePositiveGap n H hH β weights times ≤
        (1 + η) * physicalLocalPauliCkgDampedPositiveGap n H hH β := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0 : ℕ) < 1) (one_lt_localPauliDimension hn))
  have htwo := fun X => energy_two_sided_of_abs_sub (herr X)
  let L := physicalDllNodeParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times
  have hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L :=
    physicalDllNodeParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times
  have hnn := physicalDllNodeParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times hw
  have hroot := physicalDllNodeParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times
  have hker : ∀ X, L X = 0 → ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
    intro X hX
    have hzero : physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times X = 0 := by
      rw [physicalDllNodeEnergy_eq_parentOp]
      change (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re = 0
      rw [hX]
      simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    have hl := (htwo X).1
    rw [hzero] at hl
    have hle : physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤ 0 := by
      by_contra! hp
      exact (not_lt_of_ge hl) (mul_pos (sub_pos.mpr hη) hp)
    exact (physicalLocalPauliCkgDampedEnergy_eq_zero_iff hn H hH hβ X).mp
      (le_antisymm hle (physicalCkgDampedEnergy_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X))
  have hsp : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum L hL).Nonempty :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero L hL hnn
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) L _ hker)
  have hnform : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (CFC.sqrt (hermGibbs H hH β))
      (physicalLocalPauliDllNodePositiveGap n H hH β weights times) := by
    have hs := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap L hL hnn _ hroot hker
    intro X
    rw [physicalDllNodeEnergy_eq_parentOp]
    exact hs X
  have hg := physicalLocalPauliCkgDampedPositiveGap_formGap hn H hH hβ
  constructor
  · have hlo : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
        (physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
        (CFC.sqrt (hermGibbs H hH β))
        ((1 - η) * physicalLocalPauliCkgDampedPositiveGap n H hH β) := by
      intro X
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hg X) (sub_nonneg.mpr hη.le)).trans (htwo X).1
    change _ ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL
    obtain ⟨i, hi, heq⟩ := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained L hL hsp
    rw [← heq]
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap L hL _
      (physicalDllNodeEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      _ hroot _ _ hlo (ne_of_gt hi) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero L hL i)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply L hL i)
  · have hc : 0 < 1 + η := by linarith only [hη0]
    have hupper := Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer hc (fun X => (htwo X).2) hnform
    have he := physicalLocalPauliCkgDampedPositiveGap_ge_formGap hn H hH hβ
      (physicalLocalPauliDllNodePositiveGap n H hH β weights times / (1 + η)) hupper
    exact ((div_le_iff₀ hc).mp he).trans_eq (mul_comm _ _)

/-- In the actual one-tenth model, convert the error measured in the original
plain DLL units before taking the positive spectrum of the scaled node rule. -/
theorem physicalPauliProductDllNodePositiveGap_compare_ckgDamped_oneTenth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 10 : ℝ))
    (q times : ξ → ℝ) (hq : ∀ i, 0 ≤ q i) {b η : ℝ}
    (hb : 0 ≤ b) (htarget : (100 / 37 : ℝ) * b ≤ η) (hη : η < 1)
    (hquad : ∀ X, |Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) q times X -
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      b * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)) :
    (1 - η) * physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
        (fun i => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * q i) times ∧
    physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
        (fun i => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * q i) times ≤
      (1 + η) * physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hη0 : 0 ≤ η := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100 / 37) hb).trans htarget
  apply physicalLocalPauliDllNodePositiveGap_compare_ckgDamped_of_relativeError
    hn (pauliProductHamiltonian w J) hH hβ _ times (fun i => mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le (hq i))
    hη0 hη
  intro X
  rw [physicalDllNodeEnergy_scale_weights]
  let a := Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  let g := physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have hco : (37 / 100 : ℝ) * a ≤ g :=
    physicalPauliProductCkgDampedEnergy_ge_ckgC_plainDll_oneTenth
      hn w J hH hβ K hK0 k hk1 hk hK hsmall X
  have hg0 : 0 ≤ g := physicalCkgDampedEnergy_nonneg
    (pauliProductHamiltonian w J) hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have ha : a ≤ (100 / 37 : ℝ) * g := by linarith only [hco]
  calc
    _ ≤ b * a := hquad X
    _ ≤ b * ((100 / 37 : ℝ) * g) := mul_le_mul_of_nonneg_left ha hb
    _ = ((100 / 37 : ℝ) * b) * g := by ring
    _ ≤ η * g := mul_le_mul_of_nonneg_right htarget hg0

end QuantumAlgorithmResearch.GibbsParentHamiltonian

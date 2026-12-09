import QuantumAlgorithmResearch.GibbsParentHamiltonian.BlockSpectralCertification
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.CenteredResidualProjection
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


/-! Centered residual squares control actual spectral projections.
Finite-dimensional range duality supplies the reverse angle and the
full Hilbert--Schmidt projection difference. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

private theorem centered_hsInner_self_real (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X = ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re X

/-- The complete normalized local-Pauli plain parent converts an
actual centered-square certificate into spectral projection and band-trace bounds. -/
theorem physicalLocalPauliCkgPlain_centeredResidual_projection_and_trace
    {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0<β)
    (P : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hPP : ∀ X, P (P X)=P X)
    (hPG : P (CFC.sqrt (hermGibbs H hH β))=0)
    {r : ℕ} (F : (Fin r → ℂ) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hF : Function.Injective F) (hspan : LinearMap.range F=LinearMap.range P)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))
    (hcount : S.card=r) {c ρ d : ℝ}
    (hρ : 0≤ρ) (hd : 0<d) (hsmall : ρ<d)
    (hsep : ∀ i, i ∉ S →
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i≠0 →
      d^2 ≤ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i-c)^2)
    (hres : ∀ v,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)).re ≤
      ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) :
    let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hL := physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    (∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)
      (P X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)).re ≤ (ρ/d)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) ∧
    ∀ B : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)),
      |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp P)-
        Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S))| ≤ (ρ/d)*(B.card:ℝ)^2 := by
  dsimp only
  have hclose := Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_projection_certificate
    (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) P
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    hP hPP (CFC.sqrt (hermGibbs H hH β)) hPG
    (fun Z hZ => (physicalLocalPauliCkgPlainParentOp_eq_zero_iff hn H hH hβ Z).mp hZ)
    F hF hspan S hcount hρ hd hsmall hsep hres
  refine ⟨hclose, ?_⟩
  intro B
  have ht := Qatlib.Concepts.GibbsSource.SpectralGeom.source_projection_difference_trace_bound P
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut
      (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH B))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH B))
    (div_nonneg hρ hd.le) hclose
  simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_energyBand] using ht

/-- The complete normalized local-Pauli damped parent converts an
actual centered-square certificate into spectral projection and band-trace bounds. -/
theorem physicalLocalPauliCkgDamped_centeredResidual_projection_and_trace
    {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0<β)
    (P : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hPP : ∀ X, P (P X)=P X)
    (hPG : P (CFC.sqrt (hermGibbs H hH β))=0)
    {r : ℕ} (F : (Fin r → ℂ) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hF : Function.Injective F) (hspan : LinearMap.range F=LinearMap.range P)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))
    (hcount : S.card=r) {c ρ d : ℝ}
    (hρ : 0≤ρ) (hd : 0<d) (hsmall : ρ<d)
    (hsep : ∀ i, i ∉ S →
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i≠0 →
      d^2 ≤ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i-c)^2)
    (hres : ∀ v,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)).re ≤
      ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) :
    let L := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hL := physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    (∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)
      (P X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)).re ≤ (ρ/d)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) ∧
    ∀ B : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)),
      |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp P)-
        Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S))| ≤ (ρ/d)*(B.card:ℝ)^2 := by
  dsimp only
  have hclose := Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_projection_certificate
    (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) P
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    hP hPP (CFC.sqrt (hermGibbs H hH β)) hPG
    (fun Z hZ => (physicalLocalPauliCkgDampedParentOp_eq_zero_iff hn H hH hβ Z).mp hZ)
    F hF hspan S hcount hρ hd hsmall hsep hres
  refine ⟨hclose, ?_⟩
  intro B
  have ht := Qatlib.Concepts.GibbsSource.SpectralGeom.source_projection_difference_trace_bound P
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut
      (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH B))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH B))
    (div_nonneg hρ hd.le) hclose
  simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_energyBand] using ht

end QuantumAlgorithmResearch.GibbsParentHamiltonian

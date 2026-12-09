import QuantumAlgorithmResearch.GibbsParentHamiltonian.CenteredResidualProjection
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.RankSensitiveTraceTransport


/-! Rank-sensitive transport of observable traces across actual spectral projections.
The positive and negative spectral counts retain the trial-space rank. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

private theorem rankTrace_sub_selfAdjoint
    (P R : Operator D →ₗ[ℂ] Operator D)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hR : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint R) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (P-R) := by
  intro X Y
  simp only [LinearMap.sub_apply, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right]
  exact congrArg₂ (·-·) (hP X Y) (hR X Y)

/-- The original complete plain CKG parent transports every observable trace
with the cluster rank and every physical energy band with the smaller rank. -/
theorem physicalLocalPauliCkgPlain_centeredResidual_rankTrace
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
    (hsep : ∀ i, i∉S →
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i≠0 →
      d^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i-c)^2)
    (hres : ∀ v,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)).re≤
      ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) :
    let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hL := physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    (∀ (A : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
      (a b : ℝ), a≤b →
      (∀ X, a*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re) →
      (∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re≤b*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) →
      |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (A.comp P)-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (A.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S))|≤
        (b-a)*(ρ/d)*(r:ℝ)) ∧
    ∀ B : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)),
      |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp P)-
        Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S))|≤(ρ/d)*min (r:ℝ) ((B.card:ℝ)^2) := by
  dsimp only
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_observable_trace_certificate
    (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) P
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    hP hPP (CFC.sqrt (hermGibbs H hH β)) hPG
    (fun Z hZ => (physicalLocalPauliCkgPlainParentOp_eq_zero_iff hn H hH hβ Z).mp hZ)
    F hF hspan S hcount hρ hd hsmall hsep hres
  refine ⟨h.1, ?_⟩
  intro B
  have hb := h.2 (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH B))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH B))
  simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_energyBand] using hb

/-- The original complete damped CKG parent transports every observable trace
with the cluster rank and every physical energy band with the smaller rank. -/
theorem physicalLocalPauliCkgDamped_centeredResidual_rankTrace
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
    (hsep : ∀ i, i∉S →
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i≠0 →
      d^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i-c)^2)
    (hres : ∀ v,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)).re≤
      ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) :
    let L := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hL := physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    (∀ (A : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
      (a b : ℝ), a≤b →
      (∀ X, a*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re) →
      (∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re≤b*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) →
      |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (A.comp P)-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (A.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S))|≤
        (b-a)*(ρ/d)*(r:ℝ)) ∧
    ∀ B : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)),
      |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp P)-
        Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S))|≤(ρ/d)*min (r:ℝ) ((B.card:ℝ)^2) := by
  dsimp only
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_observable_trace_certificate
    (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) P
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    hP hPP (CFC.sqrt (hermGibbs H hH β)) hPG
    (fun Z hZ => (physicalLocalPauliCkgDampedParentOp_eq_zero_iff hn H hH hβ Z).mp hZ)
    F hF hspan S hcount hρ hd hsmall hsep hres
  refine ⟨h.1, ?_⟩
  intro B
  have hb := h.2 (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH B))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH B))
  simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_energyBand] using hb

end QuantumAlgorithmResearch.GibbsParentHamiltonian

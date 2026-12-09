import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSubspaceProjectionTransport
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSubspaceResidualTransport
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
import QuantumAlgorithmResearch.GibbsParentHamiltonian.LowSubspaceResidualTransport
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ResidualTransport


open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

/-! Literal consumers of the exact equal-rank projector comparison.
The true spectral basis is explicit and cannot be replaced by the trial basis. -/

/-- Same finite coordinate domain expresses equal rank without assuming a
reverse angle bound. -/
example (U V : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 10))
    (hU : ∀ z, ‖U z‖=‖z‖) (hV : ∀ z, ‖V z‖=‖z‖) :
    ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U-Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection V‖ =
      ‖((ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 10)))-
        Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection V).comp U‖ :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_trialProjection_sub_eq_directed U V hU hV

/-- The closed boundary at angle norm one is included. -/
example (U V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 4))
    (hU : ∀ z, ‖U z‖=‖z‖) (hV : ∀ z, ‖V z‖=‖z‖)
    (hboundary : ‖((ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 4)))-
      Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection V).comp U‖=1) :
    ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U-Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection V‖=1 :=
  (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_trialProjection_sub_eq_directed U V hU hV).trans hboundary

/-- Equal rank is essential: a zero trial projector has zero directed defect
toward the full space although their projector distance is one. -/
example :
    ‖(0 : ℂ →L[ℂ] ℂ)-ContinuousLinearMap.id ℂ ℂ‖=1 ∧
      ‖((ContinuousLinearMap.id ℂ ℂ)-ContinuousLinearMap.id ℂ ℂ).comp
        (0 : ℂ →L[ℂ] ℂ)‖=0 := by
  norm_num

/-- Complex phases are admitted without replacing the complex space by its
real or self-adjoint part. -/
example :
    let U : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
    let V : ℂ →L[ℂ] ℂ := Complex.I • ContinuousLinearMap.id ℂ ℂ
    ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U-Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection V‖ =
      ‖((ContinuousLinearMap.id ℂ ℂ)-Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection V).comp U‖ := by
  dsimp only
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_trialProjection_sub_eq_directed _ _ (fun z => rfl)
    (fun z => by simp)

/-- The abstract source theorem consumes the actual full matrix source,
its unique kernel, spectral cut, and an exact basis representation separately. -/
example (L : Operator 3 →ₗ[ℂ] Operator 3) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (hpos : ∀ X, 0 ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re) (G : Operator 3)
    (hker : ∀ X, L X=0 → ∃ c : ℂ, X=c • G)
    (U V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3))
    (hU : ∀ z, ‖U z‖=‖z‖) (hV : ∀ z, ‖V z‖=‖z‖)
    (hVrange : Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection V=Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL 4))
    (hsep : ∀ i, 0<Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i → 4<Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i →
      5≤Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i)
    (hcenter : ∀ z, inner ℂ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector G) (U z)=0)
    (hcap : ∀ z, (inner ℂ z (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap L) U z)).re ≤ 3*‖z‖^2)
    (hres : ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialResidual (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap L) U‖ ≤ (1:ℝ)/1000) :
    ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U-Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL 4)‖ ≤ (1:ℝ)/2000 := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.source_low_trialProjection_sub_norm_le L hL hpos G hker U V hU hV
    (by norm_num : (4:ℝ)<5) (by norm_num : (3:ℝ)<5) hVrange hsep hcenter hcap hres
  norm_num at h ⊢
  exact h

/-- Whole-source Plain CKG consumption at the physical scale f. The residual
certificate is for K/f, so its actual-parent bound is multiplied by f here. -/
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian)
    (U V : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)))
    (hU : ∀ z, ‖U z‖=‖z‖) (hV : ∀ z, ‖V z‖=‖z‖)
    {f : ℝ} (hf : 0<f)
    (hVrange : Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection V = Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
        (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f)))
    (hsep : ∀ i,
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i →
      4*f < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i →
      (51/10)*f ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i)
    (hcenter : ∀ z, inner ℂ
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector (CFC.sqrt (hermGibbs H hH 1))) (U z)=0)
    (hcap : ∀ z, (inner ℂ z
      (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgPlainParentOp H hH 1
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))) U z)).re ≤ ((39/10)*f)*‖z‖^2)
    (hres : ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialResidual (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgPlainParentOp H hH 1
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))) U‖ ≤ f/250000) :
    ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U - Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
        (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f))‖
      ≤ (1:ℝ)/300000 := by
  rw [← hVrange, Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_trialProjection_sub_eq_directed U V hU hV, hVrange]
  have h := physicalCkgPlain_low_trial_norm_le (by norm_num : 0<2) H hH
    (by norm_num : (0:ℝ)<1) U
    (show 4*f < (51/10)*f by nlinarith)
    (show (39/10)*f < (51/10)*f by nlinarith)
    hsep hcenter hcap hres
  have hc : (f/250000) / ((51/10)*f-(39/10)*f) = (1:ℝ)/300000 := by
    field_simp
    ring
  simpa only [hc] using h

/-- Whole-source Damped CKG consumption at the physical scale f. The residual
certificate is for K/f, so its actual-parent bound is multiplied by f here. -/
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian)
    (U V : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)))
    (hU : ∀ z, ‖U z‖=‖z‖) (hV : ∀ z, ‖V z‖=‖z‖)
    {f : ℝ} (hf : 0<f)
    (hVrange : Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection V = Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
        (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f)))
    (hsep : ∀ i,
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i →
      4*f < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i →
      (51/10)*f ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i)
    (hcenter : ∀ z, inner ℂ
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector (CFC.sqrt (hermGibbs H hH 1))) (U z)=0)
    (hcap : ∀ z, (inner ℂ z
      (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgDampedParentOp H hH 1
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))) U z)).re ≤ ((39/10)*f)*‖z‖^2)
    (hres : ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialResidual (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgDampedParentOp H hH 1
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))) U‖ ≤ f/1000000) :
    ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U - Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
        (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f))‖
      ≤ (1:ℝ)/1200000 := by
  rw [← hVrange, Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_trialProjection_sub_eq_directed U V hU hV, hVrange]
  have h := physicalCkgDamped_low_trial_norm_le (by norm_num : 0<2) H hH
    (by norm_num : (0:ℝ)<1) U
    (show 4*f < (51/10)*f by nlinarith)
    (show (39/10)*f < (51/10)*f by nlinarith)
    hsep hcenter hcap hres
  have hc : (f/1000000) / ((51/10)*f-(39/10)*f) = (1:ℝ)/1200000 := by
    field_simp
    ring
  simpa only [hc] using h

#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.lower_bound_adjoint_sq
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.reverse_directed_le
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_trialProjection_sub_le_of_directed
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_trialProjection_sub_eq_directed
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.source_low_trialProjection_sub_norm_le

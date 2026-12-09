import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSubspaceSpectralBasis
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSubspaceResidualTransport
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
import QuantumAlgorithmResearch.GibbsParentHamiltonian.LowSubspaceResidualTransport
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ResidualTransport
open QuantumAlgorithmResearch.GibbsParentHamiltonian


open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

/-! Literal consumers construct the true spectral basis internally from the
actual source cut and its cardinality. No true-basis or angle witness is supplied. -/

/-- Canonical columns for an arbitrary actual spectral cut are isometric and
their orthogonal projector is exactly that cut. -/
example (L : Operator 3 →ₗ[ℂ] Operator 3) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (S : Finset (Fin 3 × Fin 3)) :
    (∀ z, ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceCutColumns L hL S z‖=‖z‖) ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceCutColumns L hL S)=Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S) :=
  ⟨Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceCutColumns_norm L hL S, Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceCutColumns_projection L hL S⟩

/-- An actual spectral count supplies standard Fin 2 coordinates. -/
example (L : Operator 3 →ₗ[ℂ] Operator 3) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (S : Finset (Fin 3 × Fin 3)) (hcard : S.card=2) :
    (∀ z : EuclideanSpace ℂ (Fin 2), ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceCutColumnsOfCard L hL S hcard z‖=‖z‖) ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceCutColumnsOfCard L hL S hcard)=
        Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S) :=
  ⟨Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceCutColumnsOfCard_norm L hL S hcard,
    Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceCutColumnsOfCard_projection L hL S hcard⟩

/-- Empty true cuts are supported without a hidden positive-rank assumption. -/
example (L : Operator 2 →ₗ[ℂ] Operator 2) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceCutColumnsOfCard L hL ∅ (by simp : (∅ : Finset (Fin 2 × Fin 2)).card=0)=0 := by
  ext z : 1
  have hz : z=0 := Subsingleton.elim _ _
  simp [hz]

set_option maxRecDepth 2048 in
/-- Whole-source Plain CKG consumption at the physical scale f. The residual
certificate is for K/f, so its actual-parent bound is multiplied by f here. -/
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian)
    (U : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)))
    (hU : ∀ z, ‖U z‖=‖z‖)
    {f : ℝ} (hf : 0<f)
    (hcard : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes
        (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f)).card=6)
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
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.source_low_trialProjection_sub_norm_le_of_card (D := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) (q := 6)
    (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
    (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
    (physicalCkgPlainParentOp_nonneg H hH (by norm_num : (0:ℝ)<1) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
    (CFC.sqrt (hermGibbs H hH 1))
    (fun X hX => (physicalLocalPauliCkgPlainParentOp_eq_zero_iff
      (by norm_num : 0<2) H hH (by norm_num : (0:ℝ)<1) X).mp hX)
    hcard U hU
    (show 4*f < (51/10)*f by nlinarith)
    (show (39/10)*f < (51/10)*f by nlinarith)
    hsep hcenter hcap hres
  have hc : (f/250000) / ((51/10)*f-(39/10)*f) = (1:ℝ)/300000 := by
    field_simp
    ring
  simpa only [hc] using h

set_option maxRecDepth 2048 in
/-- Whole-source Damped CKG consumption at the physical scale f. The residual
certificate is for K/f, so its actual-parent bound is multiplied by f here. -/
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian)
    (U : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)))
    (hU : ∀ z, ‖U z‖=‖z‖)
    {f : ℝ} (hf : 0<f)
    (hcard : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes
        (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f)).card=6)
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
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.source_low_trialProjection_sub_norm_le_of_card (D := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) (q := 6)
    (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
    (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
    (physicalCkgDampedParentOp_nonneg H hH (by norm_num : (0:ℝ)<1) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
    (CFC.sqrt (hermGibbs H hH 1))
    (fun X hX => (physicalLocalPauliCkgDampedParentOp_eq_zero_iff
      (by norm_num : 0<2) H hH (by norm_num : (0:ℝ)<1) X).mp hX)
    hcard U hU
    (show 4*f < (51/10)*f by nlinarith)
    (show (39/10)*f < (51/10)*f by nlinarith)
    hsep hcenter hcap hres
  have hc : (f/1000000) / ((51/10)*f-(39/10)*f) = (1:ℝ)/1200000 := by
    field_simp
    ring
  simpa only [hc] using h

#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceCutColumns_projection
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceCutColumnsOfCard_projection
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.source_low_trialProjection_sub_norm_le_of_card

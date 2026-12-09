import QuantumAlgorithmResearch.GibbsParentHamiltonian.LowSpectralTraceLeakage
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Positive
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSubspaceResidualTransport
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity


/-! A dimension-free residual separation estimate for a complete trial block.
The norming singular vector is obtained internally from a compact sphere, and
the Gram eigenvector equation follows from its actual extremum. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
namespace ResidualTransport

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

section ActualSource
variable {D : ℕ}

/-- The original complete Plain CKG parent supplies positivity and its unique
Gibbs kernel internally. The certified full residual and omitted positive
spectrum are the remaining inputs; no eigenvector approximation is assumed. -/
theorem physicalCkgPlain_low_trial_norm_le {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (U : E →L[ℂ] EuclideanSpace ℂ
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))
    {cutoff μ lam η : ℝ} (hcut : cutoff < μ) (hgap : lam < μ)
    (hsep : ∀ i,
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i →
      cutoff < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i →
      μ ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i)
    (hcenter : ∀ z, inner ℂ
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector (CFC.sqrt (hermGibbs H hH β))) (U z) = 0)
    (hcap : ∀ z, (inner ℂ z
      (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgPlainParentOp H hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))) U z)).re ≤ lam * ‖z‖ ^ 2)
    (hres : ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialResidual (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgPlainParentOp H hH β
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))) U‖ ≤ η) :
    ‖((ContinuousLinearMap.id ℂ (EuclideanSpace ℂ
        (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))) -
      Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) cutoff)).comp U‖
      ≤ η / (μ - lam) :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.source_low_trial_norm_le
    (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgPlainParentOp_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (CFC.sqrt (hermGibbs H hH β))
    (fun X hX => (physicalLocalPauliCkgPlainParentOp_eq_zero_iff hn H hH hβ X).mp hX)
    U hcut hgap hsep hcenter hcap hres

/-- The original complete Damped CKG parent supplies positivity and its unique
Gibbs kernel internally. The certified full residual and omitted positive
spectrum are the remaining inputs; no eigenvector approximation is assumed. -/
theorem physicalCkgDamped_low_trial_norm_le {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (U : E →L[ℂ] EuclideanSpace ℂ
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))
    {cutoff μ lam η : ℝ} (hcut : cutoff < μ) (hgap : lam < μ)
    (hsep : ∀ i,
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i →
      cutoff < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i →
      μ ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i)
    (hcenter : ∀ z, inner ℂ
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector (CFC.sqrt (hermGibbs H hH β))) (U z) = 0)
    (hcap : ∀ z, (inner ℂ z
      (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgDampedParentOp H hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))) U z)).re ≤ lam * ‖z‖ ^ 2)
    (hres : ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialResidual (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgDampedParentOp H hH β
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))) U‖ ≤ η) :
    ‖((ContinuousLinearMap.id ℂ (EuclideanSpace ℂ
        (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))) -
      Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) cutoff)).comp U‖
      ≤ η / (μ - lam) :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.source_low_trial_norm_le
    (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalCkgDampedParentOp_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (CFC.sqrt (hermGibbs H hH β))
    (fun X hX => (physicalLocalPauliCkgDampedParentOp_eq_zero_iff hn H hH hβ X).mp hX)
    U hcut hgap hsep hcenter hcap hres

end ActualSource

end ResidualTransport
end QuantumAlgorithmResearch.GibbsParentHamiltonian

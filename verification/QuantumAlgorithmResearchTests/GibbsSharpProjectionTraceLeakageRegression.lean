import Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionTraceLeakage
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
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

/-! Actual-source sharp trace consumers. The trial rank is six, while the
two-leg physical band's rank is four. The two dimensions are not substituted
for one another. Numeric certificate premises remain explicit. -/

namespace GibbsSharpProjectionTraceLeakageRegression

/-- Exact scalar root brackets certify the final trace budgets in the kernel. -/
private theorem trace_budget {eps tau A B lower : ℝ}
    (heps : 0≤eps) (heps1 : eps≤1) (hA : 0≤A) (hAsq : A^2≤tau-2)
    (hB : 0≤B) (hBsq : 6-tau≤B^2)
    (hpos : 0≤(1-eps^2)*A-eps*B)
    (hstrict : lower<2+((1-eps^2)*A-eps*B)^2) :
    lower<max 0 (2+(max 0 (Real.sqrt (1-eps^2)*Real.sqrt (tau-2)-
      eps*Real.sqrt (6-tau)))^2) := by
  have he : 0≤1-eps^2 := by nlinarith
  have he1 : 1-eps^2≤1 := by nlinarith [sq_nonneg eps]
  have hc : 1-eps^2≤Real.sqrt (1-eps^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hsa : A≤Real.sqrt (tau-2) := Real.le_sqrt_of_sq_le hAsq
  have hsb : Real.sqrt (6-tau)≤B := (Real.sqrt_le_left hB).mpr hBsq
  have hp := mul_le_mul hc hsa hA (Real.sqrt_nonneg (1-eps^2))
  have hn := mul_le_mul_of_nonneg_left hsb heps
  have hh : (1-eps^2)*A-eps*B≤
      Real.sqrt (1-eps^2)*Real.sqrt (tau-2)-eps*Real.sqrt (6-tau) := by linarith
  have hs := (sq_le_sq₀ hpos (le_max_left _ _)).mpr (hh.trans (le_max_right _ _))
  exact (hstrict.trans_le (add_le_add (le_refl 2) hs)).trans_le (le_max_right _ _)

theorem plain_trace_budget :
    (505793:ℝ)/100000<max 0 (2+
      (max 0 (Real.sqrt (1-((1:ℝ)/300000)^2)*Real.sqrt (505794193/100000000-2)-
        ((1:ℝ)/300000)*Real.sqrt (6-505794193/100000000)))^2) :=
  trace_budget (A := (174869720:ℝ)/100000000) (B := (97059676:ℝ)/100000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem damped_trace_budget :
    (1013933:ℝ)/200000<max 0 (2+
      (max 0 (Real.sqrt (1-((1:ℝ)/1200000)^2)*Real.sqrt (506966874/100000000-2)-
        ((1:ℝ)/1200000)*Real.sqrt (6-506966874/100000000)))^2) :=
  trace_budget (A := (175204701:ℝ)/100000000) (B := (96453682:ℝ)/100000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Empty bands recover all of the low-space trace, including rank zero. -/
example {r eps : ℝ} (hr : 0≤r) :
    max 0 (r-0+(max 0 (Real.sqrt (1-eps^2)*Real.sqrt (0-r+r)-
      eps*Real.sqrt (r-r)))^2)=r := by
  simp [hr]

/-- Fin 0 trial coordinates need no hidden nonzero rank premise. -/
example (U : EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 3×Fin 3)) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sourceOfMap (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U))=0 := by
  have hU (z : EuclideanSpace ℂ (Fin 0)) : ‖U z‖=‖z‖ := by
    have hz : z=0 := Subsingleton.elim _ _
    simp [hz]
  simpa only [Nat.cast_zero] using Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sourceTrace_trialProjection U hU

/-- A full source trace certificate is separate from a uniform vector floor. -/
example (P R Q : Operator 3 →ₗ[ℂ] Operator 3)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hPP : ∀ X, P (P X)=P X)
    (hR : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint R) (hRR : ∀ X, R (R X)=R X)
    (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q) (hQQ : ∀ X, Q (Q X)=Q X)
    (hdist : ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap P-Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap R‖≤(1:ℝ)/1000)
    (hrank : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace P=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace R)
    (htrial : (3:ℝ)/2≤Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace P-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (P.comp Q)) :
    max 0 (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace R-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace Q+
      (max 0 (Real.sqrt (1-((1:ℝ)/1000)^2)*
        Real.sqrt (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace Q-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace R+3/2)-
        ((1:ℝ)/1000)*Real.sqrt (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace R-3/2)))^2)≤
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace R-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (R.comp Q) :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.source_trace_sharp_leakage P R Q hP hPP hR hRR hQ hQQ
    (by norm_num) (by norm_num) hdist hrank htrial



/-- The small leakage quadratic form supplies the whole trial-block premise,
including complex coherent combinations of its columns. -/
example (U : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ (Fin 16))
    (Q : EuclideanSpace ℂ (Fin 16) →L[ℂ] EuclideanSpace ℂ (Fin 16))
    (hU : ∀ z, ‖U z‖=‖z‖) (hQ : IsSelfAdjoint Q)
    (hQQ : ∀ x, Q (Q x)=Q x) {a : ℝ}
    (hfloor : ∀ z, a*‖z‖^2≤
      (inner ℂ z ((ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 6))-
        Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression Q U) z)).re) :
    ∀ z, a*‖z‖^2≤‖U z-Q (U z)‖^2 := by
  intro z
  simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.trial_leakage_quadratic U Q hU hQ hQQ] using hfloor z

set_option maxRecDepth 2048 in
/-- Actual Plain CKG low-space total leakage. The six-dimensional low cut
and four-dimensional physical band both remain tied to their actual sources. -/
theorem physicalPlainTraceSharp
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2))) (hS : S.card=2)
    (U : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)))
    (hU : ∀ z, ‖U z‖=‖z‖)
    {f : ℝ} (hf : 0<f)
    (hcard : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes
        (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f)).card=6)
    (hsep : ∀ i,
      0<Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i →
      4*f<Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i →
      (51/10)*f≤Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i)
    (hcenter : ∀ z, inner ℂ
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector (CFC.sqrt (hermGibbs H hH 1))) (U z)=0)
    (hcap : ∀ z, (inner ℂ z
      (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgPlainParentOp H hH 1
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))) U z)).re≤((39/10)*f)*‖z‖^2)
    (hres : ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialResidual (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgPlainParentOp H hH 1
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))) U‖≤f/250000)
    (htrial : (505794193:ℝ)/100000000≤
      (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 6))
        (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 6))-
          Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S))) U).toLinearMap).re) :
    (505793:ℝ)/100000<6-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace
      ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
        (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f)).comp
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S))) := by
  have hc : (f/250000) / ((51/10)*f-(39/10)*f)=(1:ℝ)/300000 := by
    field_simp
    ring
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.source_low_energy_band_trace_sharp_leakage_of_card
    (D := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) (q := 6) (eps := (1:ℝ)/300000)
    (tau := (505794193:ℝ)/100000000)
    (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
    (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
    (physicalCkgPlainParentOp_nonneg H hH (by norm_num : (0:ℝ)<1) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
    (CFC.sqrt (hermGibbs H hH 1))
    (fun Y hY => (physicalLocalPauliCkgPlainParentOp_eq_zero_iff
      (by norm_num : 0<2) H hH (by norm_num : (0:ℝ)<1) Y).mp hY)
    hcard U hU
    (show 4*f<(51/10)*f by nlinarith)
    (show (39/10)*f<(51/10)*f by nlinarith)
    hsep hcenter hcap hres (by norm_num) (by norm_num) (le_of_eq hc) H hH S
    (by
      rw [Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.source_trial_leakage_trace]
      exact htrial)
  have hb : (S.card:ℝ)^2=4 := by norm_num [hS]
  rw [hb] at h
  norm_num only [Nat.cast_ofNat] at h
  have hbudget := plain_trace_budget
  norm_num only at hbudget
  exact hbudget.trans_le h


set_option maxRecDepth 2048 in
/-- Actual Damped CKG low-space total leakage. The six-dimensional low cut
and four-dimensional physical band both remain tied to their actual sources. -/
theorem physicalDampedTraceSharp
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2))) (hS : S.card=2)
    (U : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)))
    (hU : ∀ z, ‖U z‖=‖z‖)
    {f : ℝ} (hf : 0<f)
    (hcard : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes
        (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f)).card=6)
    (hsep : ∀ i,
      0<Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i →
      4*f<Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i →
      (51/10)*f≤Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i)
    (hcenter : ∀ z, inner ℂ
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector (CFC.sqrt (hermGibbs H hH 1))) (U z)=0)
    (hcap : ∀ z, (inner ℂ z
      (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgDampedParentOp H hH 1
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))) U z)).re≤((39/10)*f)*‖z‖^2)
    (hres : ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialResidual (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgDampedParentOp H hH 1
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))) U‖≤f/1000000)
    (htrial : (506966874:ℝ)/100000000≤
      (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 6))
        (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 6))-
          Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S))) U).toLinearMap).re) :
    (1013933:ℝ)/200000<6-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace
      ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
        (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f)).comp
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S))) := by
  have hc : (f/1000000) / ((51/10)*f-(39/10)*f)=(1:ℝ)/1200000 := by
    field_simp
    ring
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.source_low_energy_band_trace_sharp_leakage_of_card
    (D := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) (q := 6) (eps := (1:ℝ)/1200000)
    (tau := (506966874:ℝ)/100000000)
    (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
    (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
    (physicalCkgDampedParentOp_nonneg H hH (by norm_num : (0:ℝ)<1) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
    (CFC.sqrt (hermGibbs H hH 1))
    (fun Y hY => (physicalLocalPauliCkgDampedParentOp_eq_zero_iff
      (by norm_num : 0<2) H hH (by norm_num : (0:ℝ)<1) Y).mp hY)
    hcard U hU
    (show 4*f<(51/10)*f by nlinarith)
    (show (39/10)*f<(51/10)*f by nlinarith)
    hsep hcenter hcap hres (by norm_num) (by norm_num) (le_of_eq hc) H hH S
    (by
      rw [Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.source_trial_leakage_trace]
      exact htrial)
  have hb : (S.card:ℝ)^2=4 := by norm_num [hS]
  rw [hb] at h
  norm_num only [Nat.cast_ofNat] at h
  have hbudget := damped_trace_budget
  norm_num only at hbudget
  exact hbudget.trans_le h


#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.projection_family_amplitude_le
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.source_trace_sharp_leakage
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sourceTrace_trialProjection
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.source_trial_leakage_trace
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.trial_leakage_quadratic
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.source_low_trace_sharp_leakage_of_card
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.source_low_energy_band_trace_sharp_leakage_of_card
#print axioms plain_trace_budget
#print axioms damped_trace_budget
#print axioms physicalPlainTraceSharp
#print axioms physicalDampedTraceSharp

end GibbsSharpProjectionTraceLeakageRegression

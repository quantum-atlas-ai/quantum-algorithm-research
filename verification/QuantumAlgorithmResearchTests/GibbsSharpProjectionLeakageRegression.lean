import Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSubspaceResidualTransport
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
import QuantumAlgorithmResearch.GibbsParentHamiltonian.LowSubspaceResidualTransport
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ResidualTransport
open QuantumAlgorithmResearch.GibbsParentHamiltonian


open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

/-! Sharp complex-Hilbert-space leakage consumers. The physical statements
retain the actual CKG source, actual positive-low cut and physical two-leg band.
The rational hypotheses are finite-certificate interfaces, not asserted facts
about a concrete Hamiltonian. -/

namespace GibbsSharpProjectionLeakageRegression

/-- Zero error returns the original probability. -/
example : Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage 0 ((7:ℝ)/10)=7/10 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage_zero (by norm_num)

/-- The closed error boundary includes total rotation. -/
example : Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage 1 ((7:ℝ)/10)=0 := Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage_one _

/-- A probability below the squared angle budget must be clamped to zero. -/
example : Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage ((3:ℝ)/5) (1/100)=0 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage_eq_zero_of_le_sq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Squaring a negative amplitude without the clamp gives a false positive. -/
example :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage ((3:ℝ)/5) 0=0 ∧
      (Real.sqrt (1-((3:ℝ)/5)^2)*Real.sqrt 0-
        ((3:ℝ)/5)*Real.sqrt (1-0))^2=9/25 := by
  constructor
  · exact Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage_eq_zero_of_le_sq (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · norm_num

/-- A positive-amplitude exact scalar instance. -/
example : Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage ((3:ℝ)/5) (16/25)=49/625 := by
  have h16 : Real.sqrt ((16:ℝ)/25)=4/5 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h9 : Real.sqrt ((9:ℝ)/25)=3/5 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage,h16,h9]

/-- A complex phase is admitted in the empty-band endpoint. -/
example : Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage 0 1≤‖Complex.I-(0 : ℂ →L[ℂ] ℂ) Complex.I‖^2 := by
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.uniform_sharp_leakage (ContinuousLinearMap.id ℂ ℂ)
    (ContinuousLinearMap.id ℂ ℂ) (0 : ℂ →L[ℂ] ℂ)
    (IsSelfAdjoint.one _) (fun x => rfl) (IsSelfAdjoint.one _) (fun x => rfl)
    (IsSelfAdjoint.zero _) (by simp) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp)
    (fun x _ => by simp) Complex.I (by simp) rfl

/-- The full-band endpoint has zero leakage, without requiring a positive gap. -/
example : Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage 0 0≤
    ‖Complex.I-(ContinuousLinearMap.id ℂ ℂ) Complex.I‖^2 := by
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.uniform_sharp_leakage (ContinuousLinearMap.id ℂ ℂ)
    (ContinuousLinearMap.id ℂ ℂ) (ContinuousLinearMap.id ℂ ℂ)
    (IsSelfAdjoint.one _) (fun x => rfl) (IsSelfAdjoint.one _) (fun x => rfl)
    (IsSelfAdjoint.one _) (fun x => rfl) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp)
    (fun x _ => by simp) Complex.I (by simp) rfl

/-- Zero low-rank projections are legal in the pointwise geometry. -/
example : Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage 0 (‖(0 : ℂ →L[ℂ] ℂ) Complex.I‖^2)≤
    ‖(0 : ℂ →L[ℂ] ℂ) Complex.I‖^2 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage_le_projection_norm_sq (0 : ℂ →L[ℂ] ℂ) 0
    (IsSelfAdjoint.zero _) (by simp) (IsSelfAdjoint.zero _) (by simp)
    (by norm_num) (by norm_num) (by simp) Complex.I (by simp)

theorem plain_budget :
    (429431:ℝ)/1000000<Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage (1/300000) (42943459/100000000) := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.square_budget_le_sharpLeakage (eps := (1:ℝ)/300000)
    (a := (42943459:ℝ)/100000000) (A := (6553125:ℝ)/10000000) (B := (757:ℝ)/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (by norm_num) h

theorem damped_budget :
    (429433:ℝ)/1000000<Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage (1/1200000) (42943459/100000000) := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.square_budget_le_sharpLeakage (eps := (1:ℝ)/1200000)
    (a := (42943459:ℝ)/100000000) (A := (6553125:ℝ)/10000000) (B := (757:ℝ)/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (by norm_num) h


set_option maxRecDepth 2048 in
/-- Actual Plain CKG energy-band leakage. The normalized-source residual
certificate is rescaled by the positive physical factor f before transport. -/
theorem physicalPlainSharp
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)))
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
    (htrial : ∀ z, ((42943459:ℝ)/100000000)*‖z‖^2≤
      ‖U z-Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)) (U z)‖^2)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1)
    (hRX : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
      (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
      (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f) X=X) :
    (429431:ℝ)/1000000<
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  have hc : (f/250000) / ((51/10)*f-(39/10)*f)=(1:ℝ)/300000 := by
    field_simp
    ring
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.source_low_energy_band_sharp_leakage_of_card
    (D := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) (q := 6) (eps := (1:ℝ)/300000)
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
    (by norm_num) (by norm_num) htrial X hX hRX
  exact plain_budget.trans_le h


set_option maxRecDepth 2048 in
/-- Actual Damped CKG energy-band leakage. The normalized-source residual
certificate is rescaled by the positive physical factor f before transport. -/
theorem physicalDampedSharp
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)))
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
    (htrial : ∀ z, ((42943459:ℝ)/100000000)*‖z‖^2≤
      ‖U z-Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)) (U z)‖^2)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1)
    (hRX : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
      (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
      (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f) X=X) :
    (429433:ℝ)/1000000<
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  have hc : (f/1000000) / ((51/10)*f-(39/10)*f)=(1:ℝ)/1200000 := by
    field_simp
    ring
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.source_low_energy_band_sharp_leakage_of_card
    (D := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) (q := 6) (eps := (1:ℝ)/1200000)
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
    (by norm_num) (by norm_num) htrial X hX hRX
  exact damped_budget.trans_le h


#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.sharpLeakage_le_projection_norm_sq
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.uniform_sharp_leakage
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.source_low_sharp_leakage_of_card
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage.source_low_energy_band_sharp_leakage_of_card
#print axioms plain_budget
#print axioms damped_budget
#print axioms physicalPlainSharp
#print axioms physicalDampedSharp

end GibbsSharpProjectionLeakageRegression

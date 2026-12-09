import QuantumAlgorithmResearch.GibbsParentHamiltonian.ApproximateEnergyBandLeakage
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.ApproximateEnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage


open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder

/-! Literal physical consumers keep the actual parent, its energy, the
complete normalized Pauli family and the same trial in every premise. -/

example {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β α Elo Ehi η c : ℝ} (hβ : 0<β)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (hS : S.Nonempty)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1)
    (horth : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X=0)
    (hElo : Elo≤physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (hEhi : physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X≤Ehi)
    (hη : 0≤η)
    (hres : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X-(c:ℂ) • X)
      (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X-(c:ℂ) • X)).re≤η^2)
    (hαB : α≤1/Real.sqrt 2) (hgap : Ehi<α)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))) *
      ((α-Ehi)^2 / ((α-Ehi)*(1/Real.sqrt 2-Elo)+2*η^2+
        2*η*Real.sqrt ((α-Ehi)*((1/Real.sqrt 2-Elo)-(α-Ehi))+η^2)))≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re :=
  physicalCkgPlain_trial_energyBand_leakage
    hn H hH hβ S hS X hX horth hElo hEhi hη hres le_rfl hαB hgap hband

example {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β α Elo Ehi η c : ℝ} (hβ : 0<β)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (hS : S.Nonempty)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1)
    (horth : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X=0)
    (hElo : Elo≤physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (hEhi : physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X≤Ehi)
    (hη : 0≤η)
    (hres : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X-(c:ℂ) • X)
      (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X-(c:ℂ) • X)).re≤η^2)
    (hαB : α≤1/Real.sqrt 2) (hgap : Ehi<α)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))) *
      ((α-Ehi)^2 / ((α-Ehi)*(1/Real.sqrt 2-Elo)+2*η^2+
        2*η*Real.sqrt ((α-Ehi)*((1/Real.sqrt 2-Elo)-(α-Ehi))+η^2)))≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re :=
  physicalCkgDamped_trial_energyBand_leakage
    hn H hH hβ S hS X hX horth hElo hEhi hη hres le_rfl hαB hgap hband

/-! A tighter independently certified cap and an already centered
compression use the complete physical plain parent in the generic budget. -/

example {n : ℕ} (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β B α Elo Ehi η c w ell : ℝ}
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1)
    (hcenter : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β))
      (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)=0)
    (hElo : Elo≤physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (hEhi : physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X≤Ehi)
    (hη : 0≤η)
    (hres : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X-(c:ℂ) • X)
      (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X-(c:ℂ) • X)).re≤η^2)
    (hαB : α≤B) (hgap : Ehi<α)
    (hcap : ∀ Y, physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y≤
      B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y)
    (hw : 0≤w) (hell : 0≤ell)
    (hroot : (α-Ehi)*((B-Elo)-(α-Ehi))+η^2≤w^2)
    (hbudget : ell*((α-Ehi)*(B-Elo)+2*η^2+2*η*w)≤(α-Ehi)^2) :
    ell≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
      (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.source_trial_compression_budget
    (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S))
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S))
    (CFC.sqrt (hermGibbs H hH β)) X hX hcenter
    (by simpa only [physicalCkgPlainEnergy_eq_parentOp] using hElo)
    (by simpa only [physicalCkgPlainEnergy_eq_parentOp] using hEhi)
    hη hres hαB hgap
    (fun Y => by simpa only [physicalCkgPlainEnergy_eq_parentOp] using hcap Y)
    (fun Y hf ho => by
      simpa only [physicalCkgPlainEnergy_eq_parentOp] using hband Y hf ho)
    hw hell hroot hbudget

/-- The explicit polynomial budget used in the two-spin interval replay. -/
example : (33/50:ℝ)≤Qatlib.Concepts.GibbsSource.SpectralGeom.residualLeakageFactor (6-39/10) (7-193/50) (1/50) := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.residual_leakage_budget (w:=3/2) <;> norm_num

/-- Zero residual recovers the original exact-eigenvector factor. -/
example (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.residualLeakageFactor a b 0=a/b := by
  simp only [Qatlib.Concepts.GibbsSource.SpectralGeom.residualLeakageFactor, zero_pow (by decide : 2≠0), mul_zero,
    zero_mul, add_zero]
  field_simp

/-- Exact normalization and compression of a non-Hermitian trial.
For every diagonal Gibbs root, its compressed part is already centered. -/
example (g : Fin 4 → ℂ) :
    let P : Operator 4 := Matrix.diagonal ![0,0,1,1]
    let X : Operator 4 := !![0,0,(1519/1681:ℂ),0;
      0,0,0,0; 0,0,0,(-720/1681:ℂ); 0,0,0,0]
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1 ∧ Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Matrix.diagonal g) (P*X*P)=0 ∧
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-P*X*P) (X-P*X*P)).re=(1519/1681:ℝ)^2 := by
  norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_succ,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.sub_apply]
  simp only [starRingEnd_apply, star_ofNat]
  norm_num

#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_trial_projection_angle
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.residual_angle_lower_bound
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.residual_leakage_budget
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_rayleigh_residual_min
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_trial_centered_leakage_of_bounds
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_trial_compression_leakage_of_bounds
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_trial_compression_budget
#print axioms physicalCkgPlain_trial_energyBand_leakage
#print axioms physicalCkgDamped_trial_energyBand_leakage
#print axioms physicalCkgPlain_trial_energyBand_budget
#print axioms physicalCkgDamped_trial_energyBand_budget

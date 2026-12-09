import QuantumAlgorithmResearch.GibbsParentHamiltonian.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage


open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder

/-- The selected band, actual Gibbs mass and actual lowest plain
excitation are constructed from the actual positive spectrum. The band
floor and the condition that the gap is below alpha are explicit assumptions. -/
example {n : ℕ} (hn : 0<n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β α : ℝ} (hβ : 0<β)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (hS : S.Nonempty)
    (hα : α≤1/Real.sqrt 2)
    (hgap : physicalLocalPauliCkgPlainPositiveGap n H hH β<α)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1 ∧
      physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
        (physicalLocalPauliCkgPlainPositiveGap n H hH β:ℂ) • X ∧
      (∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
        ∑ j, Real.exp (-(β*hH.eigenvalues j))) *
        ((α-physicalLocalPauliCkgPlainPositiveGap n H hH β)/
          (1/Real.sqrt 2-physicalLocalPauliCkgPlainPositiveGap n H hH β)) ≤
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
          (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass] using
    physicalLocalPauliCkgPlainPositiveGap_band_leakage hn H hH hβ S hS hα hgap hband

/-- The selected band, actual Gibbs mass and actual lowest damped
excitation are constructed from the actual positive spectrum. The band
floor and the condition that the gap is below alpha are explicit assumptions. -/
example {n : ℕ} (hn : 0<n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β α : ℝ} (hβ : 0<β)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (hS : S.Nonempty)
    (hα : α≤1/Real.sqrt 2)
    (hgap : physicalLocalPauliCkgDampedPositiveGap n H hH β<α)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1 ∧
      physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
        (physicalLocalPauliCkgDampedPositiveGap n H hH β:ℂ) • X ∧
      (∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
        ∑ j, Real.exp (-(β*hH.eigenvalues j))) *
        ((α-physicalLocalPauliCkgDampedPositiveGap n H hH β)/
          (1/Real.sqrt 2-physicalLocalPauliCkgDampedPositiveGap n H hH β)) ≤
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
          (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass] using
    physicalLocalPauliCkgDampedPositiveGap_band_leakage hn H hH hβ S hS hα hgap hband

/-- The Gibbs mass factor 9/25 is exactly attained by the centering geometry.
All entries and identities are exact rational complex arithmetic. -/
example :
    let G : Operator 2 := !![(3/5:ℂ),0;0,(4/5:ℂ)]
    let X : Operator 2 := !![(4/5:ℂ),0;0,(-3/5:ℂ)]
    let P : Operator 2 := !![(1:ℂ),0;0,0]
    let p := (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P*G*P) (P*G*P)).re
    let Y := P*X*P-(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P*G*P) (P*X*P)/(p:ℂ)) • (P*G*P)
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1 ∧ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1 ∧ Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G X=0 ∧
      Y=0 ∧ p=9/25 ∧ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-P*X*P) (X-P*X*P)).re=9/25 := by
  norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two,
    Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.sub_apply]
  simp only [starRingEnd_apply,star_ofNat]
  norm_num [Matrix.ext_iff,Fin.forall_fin_two]

#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_centered_projection
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_eigenvector_projection_le
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_eigenvector_centered_leakage
#print axioms physicalCkgPlain_eigenvector_band_leakage
#print axioms physicalCkgDamped_eigenvector_band_leakage
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_compression_entry
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass

#print axioms physicalLocalPauliCkgPlainPositiveGap_band_leakage
#print axioms physicalLocalPauliCkgDampedPositiveGap_band_leakage

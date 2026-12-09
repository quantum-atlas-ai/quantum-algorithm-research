import QuantumAlgorithmResearch.GibbsParentHamiltonian.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage


/-! Actual positive low spectral projections and uniform energy-band leakage.
The complete Hermitian eigenbasis retains all complex source modes. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ}

theorem sourceGibbsRoot_normSq [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β))
      (CFC.sqrt (hermGibbs H hH β))).re=1 := by
  have hg : (CFC.sqrt (hermGibbs H hH β))ᴴ=CFC.sqrt (hermGibbs H hH β) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have htr : Matrix.trace (hermGibbs H hH β)=1 :=
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_isDensityOperator H hH β).2
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, hg, CFC.sqrt_mul_sqrt_self _
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg, htr]
  rfl

/-- Every coherent vector in the actual positive low spectrum of the complete
Plain CKG parent obeys the energy-band bound. A tighter certified cap is allowed. -/
theorem physicalCkgPlain_lowSpace_energyBand_of_cap {n : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β B α lam : ℝ}
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (hS : S.Nonempty)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1)
    (hlow : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
      (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) lam X=X)
    (hαB : α≤B) (hgap : lam<α)
    (hcap : ∀ Z, physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Z≤
      B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Z Z).re)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))) * ((α-lam)/(B-lam)) ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  let P := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S
  have hm := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_gibbsMass (hermGibbs H hH β) P
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S) (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_commute_gibbsRoot H hH β S)
  have hp := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass_pos H hH β S hS
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_positiveLowProjection_centered_leakage
    (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression P)
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S))
    (CFC.sqrt (hermGibbs H hH β)) X (sourceGibbsRoot_normSq H hH β)
    (physicalCkgPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) hX hlow
    (hm.symm ▸ hp) hαB hgap
    (fun Z => by rw [← physicalCkgPlainEnergy_eq_parentOp]; exact hcap Z)
    (fun Y hf ho => by
      rw [← physicalCkgPlainEnergy_eq_parentOp]
      exact hband Y hf ho)
  rw [hm, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass] at h
  exact h

/-- The original universal fused cap supplies the low-space bound internally. -/
theorem physicalCkgPlain_lowSpace_energyBand_leakage {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β α lam : ℝ} (hβ : 0<β)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (hS : S.Nonempty)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1)
    (hlow : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
      (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) lam X=X)
    (hα : α≤1/Real.sqrt 2) (hgap : lam<α)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))) * ((α-lam)/(1/Real.sqrt 2-lam)) ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re :=
  physicalCkgPlain_lowSpace_energyBand_of_cap H hH S hS X hX hlow hα hgap
    (physicalCkgPlainEnergy_le_fusedCap hn H hH hβ) hband

/-- Every coherent vector in the actual positive low spectrum of the complete
Damped CKG parent obeys the energy-band bound. A tighter certified cap is allowed. -/
theorem physicalCkgDamped_lowSpace_energyBand_of_cap {n : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β B α lam : ℝ}
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (hS : S.Nonempty)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1)
    (hlow : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
      (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) lam X=X)
    (hαB : α≤B) (hgap : lam<α)
    (hcap : ∀ Z, physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Z≤
      B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Z Z).re)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))) * ((α-lam)/(B-lam)) ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  let P := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S
  have hm := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_gibbsMass (hermGibbs H hH β) P
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S) (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_commute_gibbsRoot H hH β S)
  have hp := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass_pos H hH β S hS
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_positiveLowProjection_centered_leakage
    (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression P)
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S))
    (CFC.sqrt (hermGibbs H hH β)) X (sourceGibbsRoot_normSq H hH β)
    (physicalCkgDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) hX hlow
    (hm.symm ▸ hp) hαB hgap
    (fun Z => by rw [← physicalCkgDampedEnergy_eq_parentOp]; exact hcap Z)
    (fun Y hf ho => by
      rw [← physicalCkgDampedEnergy_eq_parentOp]
      exact hband Y hf ho)
  rw [hm, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass] at h
  exact h

/-- The original universal fused cap supplies the low-space bound internally. -/
theorem physicalCkgDamped_lowSpace_energyBand_leakage {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β α lam : ℝ} (hβ : 0<β)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (hS : S.Nonempty)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1)
    (hlow : Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
      (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) lam X=X)
    (hα : α≤1/Real.sqrt 2) (hgap : lam<α)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))) * ((α-lam)/(1/Real.sqrt 2-lam)) ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re :=
  physicalCkgDamped_lowSpace_energyBand_of_cap H hH S hS X hX hlow hα hgap
    (physicalCkgDampedEnergy_le_fusedCap hn H hH hβ) hband

end QuantumAlgorithmResearch.GibbsParentHamiltonian

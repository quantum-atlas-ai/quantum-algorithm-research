import QuantumAlgorithmResearch.GibbsParentHamiltonian.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


/-! Sharp trace leakage of an entire positive low spectral subspace.
The trace is computed from the actual source matrix and its complete basis. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ}

private theorem source_hsInner_as_real (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X = ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re X

/-- The complete plain CKG parent's actual low modes obey both sharp
trace budgets. The physical band contributes exactly |S|² source dimensions. -/
theorem physicalCkgPlain_lowSpace_energyBand_trace_of_cap {n : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β B α lam : ℝ}
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (hS : S.Nonempty)
    (hαB : α≤B) (hgap : lam<α)
    (hcap : ∀ Z, physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Z≤
      B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Z Z).re)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hL := physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let p := ∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))
    max ((((Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL lam).card:ℝ)-1+p)*((α-lam)/(B-lam)))
      (((Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL lam).card:ℝ)-((S.card:ℝ)^2-1)-1+p+
        ((S.card:ℝ)^2-1)*((α-lam)/(B-lam))) ≤
      ∑ i ∈ Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL lam,
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i-
            Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i-
            Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  dsimp only
  let P := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S
  have hm := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_gibbsMass (hermGibbs H hH β) P
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S) (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_commute_gibbsRoot H hH β S)
  have hp := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass_pos H hH β S hS
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_positiveLowProjection_sharp_trace_leakage
    (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression P)
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S))
    (CFC.sqrt (hermGibbs H hH β)) (sourceGibbsRoot_normSq H hH β)
    (physicalCkgPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (hm.symm ▸ hp) hαB hgap
    (fun Z => by rw [← physicalCkgPlainEnergy_eq_parentOp]; exact hcap Z)
    (fun Y hf ho => by
      rw [← physicalCkgPlainEnergy_eq_parentOp]
      exact hband Y hf ho)
  rw [hm, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_energyBand] at h
  exact h

/-- The complete damped CKG parent's actual low modes obey both sharp
trace budgets. The physical band contributes exactly |S|² source dimensions. -/
theorem physicalCkgDamped_lowSpace_energyBand_trace_of_cap {n : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β B α lam : ℝ}
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (hS : S.Nonempty)
    (hαB : α≤B) (hgap : lam<α)
    (hcap : ∀ Z, physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Z≤
      B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Z Z).re)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    let L := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hL := physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let p := ∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))
    max ((((Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL lam).card:ℝ)-1+p)*((α-lam)/(B-lam)))
      (((Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL lam).card:ℝ)-((S.card:ℝ)^2-1)-1+p+
        ((S.card:ℝ)^2-1)*((α-lam)/(B-lam))) ≤
      ∑ i ∈ Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL lam,
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i-
            Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i-
            Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  dsimp only
  let P := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S
  have hm := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_gibbsMass (hermGibbs H hH β) P
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S) (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_commute_gibbsRoot H hH β S)
  have hp := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass_pos H hH β S hS
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_positiveLowProjection_sharp_trace_leakage
    (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression P)
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S))
    (CFC.sqrt (hermGibbs H hH β)) (sourceGibbsRoot_normSq H hH β)
    (physicalCkgDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (hm.symm ▸ hp) hαB hgap
    (fun Z => by rw [← physicalCkgDampedEnergy_eq_parentOp]; exact hcap Z)
    (fun Y hf ho => by
      rw [← physicalCkgDampedEnergy_eq_parentOp]
      exact hband Y hf ho)
  rw [hm, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_energyBand] at h
  exact h


end QuantumAlgorithmResearch.GibbsParentHamiltonian

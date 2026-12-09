import QuantumAlgorithmResearch.GibbsParentHamiltonian.ApproximateEnergyBandLeakage
import QuantumAlgorithmResearch.GibbsParentHamiltonian.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Concepts.GibbsSource.SpectralGeom.ApproximateEnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.BlockResidualLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator


/-! Whole trial-subspace leakage from the actual off-diagonal parent residual.
The trial projection acts on the complete complex Hilbert--Schmidt space. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ}

private theorem block_inner_re_le_sqrt (X Y : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X Y).re ≤ Real.sqrt ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re) := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_re_ge_neg_sqrt X ((-1:ℂ) • Y)
  simp only [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right] at h
  norm_num at h
  linarith

/-- The original complete plain CKG parent, an actual energy band, and any
orthonormal trial family. Both uniform span leakage and sharp summed leakage
retain the independently supplied Ritz, off-diagonal, full-cap and band-floor bounds. -/
theorem physicalCkgPlain_blockTrial_energyBand_leakage {n r : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β B α lam η : ℝ}
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (hS : S.Nonempty)
    (X : Fin r → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (horth : ∀ i j, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X i) (X j)=if i=j then 1 else 0)
    (hGX : ∀ i, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) (X i)=0)
    (hαB : α≤B) (hgap : lam<α) (hη : 0≤η)
    (hritz : ∀ Y, physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)≤
        lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re)
    (hres : ∀ Y,
      let F := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X
      let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (F Y)-F (L (F Y))) (L (F Y)-F (L (F Y)))).re≤
        η^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F Y) (F Y)).re)
    (hcap : ∀ Y, physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y≤
      B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    let p := ∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))
    let d := Qatlib.Concepts.GibbsSource.SpectralGeom.residualLeakageFactor (α-lam) (B-lam) η
    (∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y=Y → p*d*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Y-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (Y-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re) ∧
    max (((r:ℝ)-1+p)*d) ((r:ℝ)-((S.card:ℝ)^2-1)-1+p+((S.card:ℝ)^2-1)*d)≤
      ∑ i, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X i-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X i-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  dsimp only
  let Q := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
  let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  let G := CFC.sqrt (hermGibbs H hH β)
  have hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L :=
    physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S)
  have hQQ : ∀ Y, Q (Q Y)=Q Y :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S)
  have hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1 := sourceGibbsRoot_normSq H hH β
  have hm := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_gibbsMass (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S) (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_commute_gibbsRoot H hH β S)
  have hp : 0<(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q G) (Q G)).re := hm.symm ▸ Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass_pos H hH β S hS
  have ht (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y))).re≤
        lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re := by
    rw [← physicalCkgPlainEnergy_eq_parentOp]
    exact hritz Y
  have hc (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re≤B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re := by
    rw [← physicalCkgPlainEnergy_eq_parentOp]
    exact hcap Y
  have hb (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hf : Q Y=Y) (ho : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0) :
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re := by
    rw [← physicalCkgPlainEnergy_eq_parentOp]
    exact hband Y hf ho
  constructor
  · intro Y hY
    have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_blockResidual_uniform_leakage L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X) Q hL
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection_selfAdjoint X) hQ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection_idempotent X horth)
      hQQ G Y hG (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection_kernel X G hGX) hY hp hαB hgap hη ht hres hc hb
    rw [hm, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass] at h
    exact h
  · have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_blockResidualFamily_sharp_trace_leakage L Q hL hQ hQQ G X hG horth hGX
      hp hαB hgap hη ht hres hc hb
    rw [hm, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_energyBand] at h
    exact h

/-- The original complete damped CKG parent, an actual energy band, and any
orthonormal trial family. Both uniform span leakage and sharp summed leakage
retain the independently supplied Ritz, off-diagonal, full-cap and band-floor bounds. -/
theorem physicalCkgDamped_blockTrial_energyBand_leakage {n r : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β B α lam η : ℝ}
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (hS : S.Nonempty)
    (X : Fin r → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (horth : ∀ i j, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X i) (X j)=if i=j then 1 else 0)
    (hGX : ∀ i, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) (X i)=0)
    (hαB : α≤B) (hgap : lam<α) (hη : 0≤η)
    (hritz : ∀ Y, physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)≤
        lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re)
    (hres : ∀ Y,
      let F := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X
      let L := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (F Y)-F (L (F Y))) (L (F Y)-F (L (F Y)))).re≤
        η^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F Y) (F Y)).re)
    (hcap : ∀ Y, physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y≤
      B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    let p := ∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))
    let d := Qatlib.Concepts.GibbsSource.SpectralGeom.residualLeakageFactor (α-lam) (B-lam) η
    (∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y=Y → p*d*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Y-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (Y-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re) ∧
    max (((r:ℝ)-1+p)*d) ((r:ℝ)-((S.card:ℝ)^2-1)-1+p+((S.card:ℝ)^2-1)*d)≤
      ∑ i, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X i-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X i-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  dsimp only
  let Q := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
  let L := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  let G := CFC.sqrt (hermGibbs H hH β)
  have hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L :=
    physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S)
  have hQQ : ∀ Y, Q (Q Y)=Q Y :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S)
  have hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1 := sourceGibbsRoot_normSq H hH β
  have hm := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_gibbsMass (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S) (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_commute_gibbsRoot H hH β S)
  have hp : 0<(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q G) (Q G)).re := hm.symm ▸ Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass_pos H hH β S hS
  have ht (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y))).re≤
        lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re := by
    rw [← physicalCkgDampedEnergy_eq_parentOp]
    exact hritz Y
  have hc (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re≤B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re := by
    rw [← physicalCkgDampedEnergy_eq_parentOp]
    exact hcap Y
  have hb (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hf : Q Y=Y) (ho : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0) :
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re := by
    rw [← physicalCkgDampedEnergy_eq_parentOp]
    exact hband Y hf ho
  constructor
  · intro Y hY
    have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_blockResidual_uniform_leakage L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X) Q hL
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection_selfAdjoint X) hQ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection_idempotent X horth)
      hQQ G Y hG (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection_kernel X G hGX) hY hp hαB hgap hη ht hres hc hb
    rw [hm, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass] at h
    exact h
  · have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_blockResidualFamily_sharp_trace_leakage L Q hL hQ hQQ G X hG horth hGX
      hp hαB hgap hη ht hres hc hb
    rw [hm, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_energyBand] at h
    exact h

end QuantumAlgorithmResearch.GibbsParentHamiltonian

import QuantumAlgorithmResearch.GibbsParentHamiltonian.EnergyBandLeakage
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SplitPairDomination
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentResidual
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Concepts.GibbsSource.SpectralGeom.ApproximateEnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage


/-! Residual-certified energy-band leakage for the original CKG parents.
The residual is measured in the full complex Hilbert--Schmidt space. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ}

private theorem hsInner_real_self (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X = ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re X

private theorem hsInner_re_le_sqrt_product (X Y : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X Y).re ≤ Real.sqrt ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re) := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_re_ge_neg_sqrt X ((-1:ℂ) • Y)
  simp only [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right] at h
  norm_num at h
  linarith

private theorem projection_norm_le_one (X Y : Operator D)
    (hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1) (hXY : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X Y=Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤1 := by
  have hYX : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y X=Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y := by
    rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_conj_swap, hXY, hsInner_real_self]
    simp
  have h := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg (X-Y)
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right] at h
  simp only [hX, hXY, hYX, Complex.sub_re] at h
  linarith

private theorem gibbsRoot_normSq [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) (CFC.sqrt (hermGibbs H hH β))).re=1 := by
  have hg : (CFC.sqrt (hermGibbs H hH β))ᴴ=CFC.sqrt (hermGibbs H hH β) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have htr : Matrix.trace (hermGibbs H hH β)=1 := (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_isDensityOperator H hH β).2
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, hg, CFC.sqrt_mul_sqrt_self _ (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg, htr]
  rfl

/-- Residual-certified leakage for the original complete plain CKG
parent and an actual energy-eigenvector band. The parent cap is derived from
the physical fused Gaussian bound and may be enlarged to a rational B. -/
theorem physicalCkgPlain_trial_energyBand_leakage {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β B α Elo Ehi η c : ℝ} (hβ : 0<β)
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
    (hB : 1/Real.sqrt 2≤B) (hαB : α≤B) (hgap : Ehi<α)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))) *
      Qatlib.Concepts.GibbsSource.SpectralGeom.residualLeakageFactor (α-Ehi) (B-Elo) η≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  let P := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S
  have hm := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_gibbsMass (hermGibbs H hH β) P
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S) (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_commute_gibbsRoot H hH β S)
  have hp := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass_pos H hH β S hS
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_trial_centered_leakage_of_bounds
    (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression P)
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S))
    (CFC.sqrt (hermGibbs H hH β)) X (gibbsRoot_normSq H hH β) hX horth
    (hm.symm ▸ hp)
    (by simpa only [physicalCkgPlainEnergy_eq_parentOp] using hElo)
    (by simpa only [physicalCkgPlainEnergy_eq_parentOp] using hEhi)
    hη hres hαB hgap
    (fun Z => by
      rw [← physicalCkgPlainEnergy_eq_parentOp]
      exact (physicalCkgPlainEnergy_le_fusedCap hn H hH hβ Z).trans
        (mul_le_mul_of_nonneg_right hB (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg Z)))
    (fun Y hf ho => by
      rw [← physicalCkgPlainEnergy_eq_parentOp]
      exact hband Y hf ho)
  rw [hm, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass] at h
  exact h

/-- A polynomial budget certifies a rational lower bound on the actual
band-exterior mass. Energy, residual, Gibbs mass and square-root enclosure
are separate explicit inputs tied to the same physical trial. -/
theorem physicalCkgPlain_trial_energyBand_budget {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β B α Elo Ehi η c w ell pLower : ℝ} (hβ : 0<β)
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
    (hB : 1/Real.sqrt 2≤B) (hαB : α≤B) (hgap : Ehi<α)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y)
    (hpLower : pLower≤∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j)))
    (hw : 0≤w) (hell : 0≤ell)
    (hroot : (α-Ehi)*((B-Elo)-(α-Ehi))+η^2≤w^2)
    (hbudget : ell*((α-Ehi)*(B-Elo)+2*η^2+2*η*w)≤(α-Ehi)^2) :
    pLower*ell≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  have he := physicalCkgPlain_trial_energyBand_leakage hn H hH hβ S hS X hX horth hElo hEhi hη hres hB hαB hgap hband
  have hscalar := Qatlib.Concepts.GibbsSource.SpectralGeom.residual_leakage_budget (sub_pos.mpr hgap)
    (by linarith only [hαB, hElo, hEhi]) hη hw hell hroot hbudget
  change ell≤Qatlib.Concepts.GibbsSource.SpectralGeom.residualLeakageFactor (α-Ehi) (B-Elo) η at hscalar
  have hp : 0≤∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j)) := by
    simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass] using
      (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass_pos H hH β S hS).le
  exact (mul_le_mul_of_nonneg_right hpLower hell).trans
    ((mul_le_mul_of_nonneg_left hscalar hp).trans he)

/-- Residual-certified leakage for the original complete damped CKG
parent and an actual energy-eigenvector band. The parent cap is derived from
the physical fused Gaussian bound and may be enlarged to a rational B. -/
theorem physicalCkgDamped_trial_energyBand_leakage {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β B α Elo Ehi η c : ℝ} (hβ : 0<β)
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
    (hB : 1/Real.sqrt 2≤B) (hαB : α≤B) (hgap : Ehi<α)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))) *
      Qatlib.Concepts.GibbsSource.SpectralGeom.residualLeakageFactor (α-Ehi) (B-Elo) η≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  let P := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S
  have hm := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_gibbsMass (hermGibbs H hH β) P
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S) (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_commute_gibbsRoot H hH β S)
  have hp := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass_pos H hH β S hS
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_trial_centered_leakage_of_bounds
    (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression P)
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S))
    (CFC.sqrt (hermGibbs H hH β)) X (gibbsRoot_normSq H hH β) hX horth
    (hm.symm ▸ hp)
    (by simpa only [physicalCkgDampedEnergy_eq_parentOp] using hElo)
    (by simpa only [physicalCkgDampedEnergy_eq_parentOp] using hEhi)
    hη hres hαB hgap
    (fun Z => by
      rw [← physicalCkgDampedEnergy_eq_parentOp]
      exact (physicalCkgDampedEnergy_le_fusedCap hn H hH hβ Z).trans
        (mul_le_mul_of_nonneg_right hB (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg Z)))
    (fun Y hf ho => by
      rw [← physicalCkgDampedEnergy_eq_parentOp]
      exact hband Y hf ho)
  rw [hm, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass] at h
  exact h

/-- A polynomial budget certifies a rational lower bound on the actual
band-exterior mass. Energy, residual, Gibbs mass and square-root enclosure
are separate explicit inputs tied to the same physical trial. -/
theorem physicalCkgDamped_trial_energyBand_budget {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β B α Elo Ehi η c w ell pLower : ℝ} (hβ : 0<β)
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
    (hB : 1/Real.sqrt 2≤B) (hαB : α≤B) (hgap : Ehi<α)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y)
    (hpLower : pLower≤∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j)))
    (hw : 0≤w) (hell : 0≤ell)
    (hroot : (α-Ehi)*((B-Elo)-(α-Ehi))+η^2≤w^2)
    (hbudget : ell*((α-Ehi)*(B-Elo)+2*η^2+2*η*w)≤(α-Ehi)^2) :
    pLower*ell≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  have he := physicalCkgDamped_trial_energyBand_leakage hn H hH hβ S hS X hX horth hElo hEhi hη hres hB hαB hgap hband
  have hscalar := Qatlib.Concepts.GibbsSource.SpectralGeom.residual_leakage_budget (sub_pos.mpr hgap)
    (by linarith only [hαB, hElo, hEhi]) hη hw hell hroot hbudget
  change ell≤Qatlib.Concepts.GibbsSource.SpectralGeom.residualLeakageFactor (α-Ehi) (B-Elo) η at hscalar
  have hp : 0≤∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j)) := by
    simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass] using
      (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass_pos H hH β S hS).le
  exact (mul_le_mul_of_nonneg_right hpLower hell).trans
    ((mul_le_mul_of_nonneg_left hscalar hp).trans he)

end QuantumAlgorithmResearch.GibbsParentHamiltonian

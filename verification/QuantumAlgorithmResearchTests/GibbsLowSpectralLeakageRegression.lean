import QuantumAlgorithmResearch.GibbsParentHamiltonian.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder

/-! Literal consumers of the actual complete parents. Unit vectors and families
are required to lie in the computed positive low spectral projector. -/

example {n : ℕ} (hn : 0<n)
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
  physicalCkgPlain_lowSpace_energyBand_leakage hn H hH hβ S hS X hX hlow hα hgap hband

example {n : ℕ}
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
    let r : ℝ := (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL lam).card
    let k : ℝ := (S.card:ℝ)^2-1
    let p := ∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))
    max ((r-1+p)*((α-lam)/(B-lam))) (r-k-1+p+k*((α-lam)/(B-lam))) ≤
      ∑ i ∈ Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL lam,
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i-
            Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i-
            Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re :=
  physicalCkgPlain_lowSpace_energyBand_trace_of_cap H hH S hS hαB hgap hcap hband

example {n : ℕ} (hn : 0<n)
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
  physicalCkgDamped_lowSpace_energyBand_leakage hn H hH hβ S hS X hX hlow hα hgap hband

example {n : ℕ}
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
    let r : ℝ := (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL lam).card
    let k : ℝ := (S.card:ℝ)^2-1
    let p := ∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))
    max ((r-1+p)*((α-lam)/(B-lam))) (r-k-1+p+k*((α-lam)/(B-lam))) ≤
      ∑ i ∈ Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL lam,
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i-
            Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i-
            Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re :=
  physicalCkgDamped_lowSpace_energyBand_trace_of_cap H hH S hS hαB hgap hcap hband

/-- A supplied orthonormal family can mix all actual low modes coherently. -/
example {n r : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β B α lam : ℝ}
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) (hS : S.Nonempty)
    (X : Fin r → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (horth : ∀ i j, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X i) (X j)=if i=j then 1 else 0)
    (hlow : ∀ i, Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
      (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      lam (X i)=X i)
    (hαB : α≤B) (hgap : lam<α)
    (hcap : ∀ Z, physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Z≤
      B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Z Z).re)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    let p := ∑ i ∈ S, Real.exp (-(β*hH.eigenvalues i)) /
      ∑ j, Real.exp (-(β*hH.eigenvalues j))
    max (((r:ℝ)-1+p)*((α-lam)/(B-lam)))
      ((r:ℝ)-((S.card:ℝ)^2-1)-1+p+((S.card:ℝ)^2-1)*((α-lam)/(B-lam))) ≤
      ∑ i, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X i-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
        (X i-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  let P := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S
  have hm := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_gibbsMass (hermGibbs H hH β) P
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S) (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_commute_gibbsRoot H hH β S)
  have hp := Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass_pos H hH β S hS
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_positiveLowFamily_sharp_trace_leakage
    (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression P)
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent P (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S))
    (CFC.sqrt (hermGibbs H hH β)) X (sourceGibbsRoot_normSq H hH β)
    (physicalCkgPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) horth hlow
    (hm.symm ▸ hp) hαB hgap
    (fun Z => by rw [← physicalCkgPlainEnergy_eq_parentOp]; exact hcap Z)
    (fun Y hf ho => by
      rw [← physicalCkgPlainEnergy_eq_parentOp]
      exact hband Y hf ho)
  rw [hm, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_energyBand] at h
  exact h

/-- Exact rational consumption of the two-spin certificate's four remaining
analytic premises. The complete parent and its actual count stay in the type. -/
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian)
    {s : ℝ} (hs : 0<s)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2))) (hS : S.card=2)
    (hmass : (119:ℝ)/1000 <
      ∑ i ∈ S, Real.exp (-hH.eigenvalues i) / ∑ j, Real.exp (-hH.eigenvalues j))
    (hcount : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes
      (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
      (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*s)).card=6)
    (hcap : ∀ Z, physicalCkgPlainEnergy H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) Z≤
      (7*s)*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Z Z).re)
    (hband : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Y*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S=Y →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH 1)) Y=0 →
      (6*s)*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤physicalCkgPlainEnergy H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) Y) :
    let L := physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
    let hL := physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
    (4119:ℝ)/1000 <
      ∑ i ∈ Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL (4*s),
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i-
            Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i-
            Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  have hn : S.Nonempty := Finset.card_pos.mp (by rw [hS]; norm_num)
  have h := physicalCkgPlain_lowSpace_energyBand_trace_of_cap H hH S hn
    (show 6*s≤7*s by linarith) (show 4*s<6*s by linarith) hcap hband
  dsimp only at h ⊢
  have hd : (6*s-4*s)/(7*s-4*s)=(2:ℝ)/3 := by field_simp; ring
  rw [hcount, hS, hd] at h
  have ht := (le_max_right _ _).trans h
  norm_num at ht
  linarith

/-- The definition excludes every mode at a nonpositive cutoff. -/
example {D : ℕ} (L : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) {lam : ℝ} (hlam : lam≤0) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL lam=∅ := by
  classical
  ext i
  simp only [Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  intro hi
  linarith [hi.1, hi.2]

/-- The empty family has zero trace, with no artificial nonempty assumption. -/
example {D : ℕ} (X : Fin 0 → Operator D) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X)=0 := by
  simpa using Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_familyProjection X (by intro i; exact Fin.elim0 i)

/-- A complex non-Hermitian mode and a centered diagonal mode saturate the
r=2, k=0, p=9/25, d=1 budget. All entries are checked exactly. -/
example :
    let G : Operator 2 := !![(3/5:ℂ),0; 0,(4/5:ℂ)]
    let P : Operator 2 := Matrix.diagonal ![1,0]
    let X : Operator 2 := !![(4/5:ℂ),0; 0,(-3/5:ℂ)]
    let Y : Operator 2 := !![0,Complex.I; 0,0]
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1 ∧ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1 ∧ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re=1 ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G X=0 ∧ Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0 ∧ Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X Y=0 ∧
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P*G*P) (P*G*P)).re=(9/25:ℝ) ∧
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-P*X*P) (X-P*X*P)).re+
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Y-P*Y*P) (Y-P*Y*P)).re=(34/25:ℝ) := by
  norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_succ,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.sub_apply,
    Complex.mul_re, Complex.mul_im]
  simp only [starRingEnd_apply, star_ofNat]
  norm_num

#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection_split_cap
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_positiveLowProjection_centered_leakage
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_projection_sharp_trace_leakage
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_positiveLowProjection_sharp_trace_leakage
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_positiveLowFamily_sharp_trace_leakage
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_positiveLow_sixMode_budget
#print axioms physicalCkgPlain_lowSpace_energyBand_leakage
#print axioms physicalCkgDamped_lowSpace_energyBand_leakage
#print axioms physicalCkgPlain_lowSpace_energyBand_trace_of_cap
#print axioms physicalCkgDamped_lowSpace_energyBand_trace_of_cap

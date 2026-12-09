import QuantumAlgorithmResearch.GibbsParentHamiltonian.BlockResidualLeakage
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.ApproximateEnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.BlockResidualLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator


open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder

/-! Literal consumers retain the actual projection, off-diagonal residual,
complete complex source space, physical sources and centered band floor. -/

/-- Zero residual recovers the invariant-subspace angle. -/
example {D : ℕ} (L P Q : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q)
    (hPP : ∀ Y, P (P Y)=P Y) (hQQ : ∀ Y, Q (Q Y)=Q Y)
    (G X : Operator D) {B α lam : ℝ}
    (hp : 0<(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q G) (Q G)).re) (hαB : α≤B) (hgap : lam<α)
    (hinvariant : ∀ Y, L (P Y)=P (L (P Y)))
    (hritz : ∀ Y, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (L (P Y))).re≤lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (P Y)).re)
    (hcap : ∀ Y, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re≤B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re)
    (hband : ∀ Y, Q Y=Y → Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCenteredProjection Q G X))
      (P (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCenteredProjection Q G X))).re≤
      ((B-α)/(B-lam))*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCenteredProjection Q G X)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCenteredProjection Q G X)).re := by
  have hr (Y : Operator D) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (P Y)-P (L (P Y))) (L (P Y)-P (L (P Y)))).re≤
        (0:ℝ)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (P Y)).re := by
    rw [sub_eq_zero.mpr (hinvariant Y)]
    simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_blockResidual_centered_angle L P Q hL hP hQ hPP hQQ G hp hαB hgap
    (le_refl 0) hritz hr hcap hband X
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.residualLeakageFactor_zero (sub_pos.mpr hgap) (by linarith only [hαB])] at h
  have hB : 0<B-lam := by linarith
  have hc : 1-(α-lam)/(B-lam)=(B-α)/(B-lam) := by field_simp; ring
  simpa only [hc] using h

private noncomputable def offDiagonalTrial : Operator 2 := Matrix.single 0 1 Complex.I

private theorem offDiagonalTrial_norm : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner offDiagonalTrial offDiagonalTrial).re=1 := by
  norm_num [offDiagonalTrial, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- A concrete complex source operator outside the Hermitian subspace. -/
example : ¬offDiagonalTrial.IsHermitian := by
  intro h
  have he := congrArg (fun A : Operator 2 => A 0 1) h
  have him := congrArg Complex.im he
  norm_num [offDiagonalTrial, Matrix.conjTranspose_apply] at him

example (L P Q : Operator 2 →ₗ[ℂ] Operator 2)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q)
    (hPP : ∀ Y, P (P Y)=P Y) (hQQ : ∀ Y, Q (Q Y)=Q Y)
    (G : Operator 2) {B α lam η : ℝ}
    (hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1) (hPG : P G=0) (hPX : P offDiagonalTrial=offDiagonalTrial)
    (hp : 0<(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q G) (Q G)).re) (hαB : α≤B) (hgap : lam<α) (hη : 0≤η)
    (hritz : ∀ Y, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (L (P Y))).re≤lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (P Y)).re)
    (hres : ∀ Y,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (P Y)-P (L (P Y))) (L (P Y)-P (L (P Y)))).re≤
        η^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (P Y)).re)
    (hcap : ∀ Y, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re≤B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re)
    (hband : ∀ Y, Q Y=Y → Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q G) (Q G)).re*Qatlib.Concepts.GibbsSource.SpectralGeom.residualLeakageFactor (α-lam) (B-lam) η≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (offDiagonalTrial-Q offDiagonalTrial) (offDiagonalTrial-Q offDiagonalTrial)).re := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_blockResidual_uniform_leakage L P Q hL hP hQ hPP hQQ G offDiagonalTrial
    hG hPG hPX hp hαB hgap hη hritz hres hcap hband
  simpa only [offDiagonalTrial_norm, mul_one] using h

/-- The six-mode interface uses a block bound, so coherent mode mixing is included. -/
example {D : ℕ} (L Q : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q) (hQQ : ∀ Y, Q (Q Y)=Q Y)
    (G : Operator D) (X : Fin 6 → Operator D) {s : ℝ} (hs : 0<s)
    (hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1)
    (horth : ∀ i j, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X i) (X j)=if i=j then 1 else 0)
    (hGX : ∀ i, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G (X i)=0)
    (hmass : (119:ℝ)/1000<(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q G) (Q G)).re) (hdim : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace Q=4)
    (hritz : ∀ Y,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y))).re≤
        ((39/10)*s)*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re)
    (hres : ∀ Y,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)))
        (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)))).re≤
        (s/10000)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re)
    (hcap : ∀ Y, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re≤(7*s)*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re)
    (hband : ∀ Y, Q Y=Y → Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0 →
      (6*s)*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re) :
    (83:ℝ)/20<∑ i, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X i-Q (X i)) (X i-Q (X i))).re :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.source_blockResidual_sixMode_budget L Q hL hQ hQQ G X hs hG horth hGX hmass hdim
    hritz hres hcap hband

/-- Literal consumer of the original complete plain physical parent. -/
example {n r : ℕ} (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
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
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)-
          Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
            (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)))
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)-
          Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
            (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)))).re≤
        η^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re)
    (hcap : ∀ Y, physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y≤B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re)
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
        (X i-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re :=
  physicalCkgPlain_blockTrial_energyBand_leakage H hH S hS X horth hGX
    hαB hgap hη hritz hres hcap hband

/-- Literal consumer of the original complete damped physical parent. -/
example {n r : ℕ} (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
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
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)-
          Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
            (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)))
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)-
          Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
            (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)))).re≤
        η^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re)
    (hcap : ∀ Y, physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y≤B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re)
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
        (X i-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X i*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re :=
  physicalCkgDamped_blockTrial_energyBand_leakage H hH S hS X horth hGX
    hαB hgap hη hritz hres hcap hband

/-- A smaller orthonormal family consumes the original enclosing projection's residual. -/
example {D r : ℕ} (L P Q : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q)
    (hPP : ∀ Y, P (P Y)=P Y) (hQQ : ∀ Y, Q (Q Y)=Q Y)
    (G : Operator D) (X : Fin r → Operator D) {B α lam η : ℝ}
    (hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1) (hPG : P G=0)
    (horth : ∀ i j, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X i) (X j)=if i=j then 1 else 0)
    (hPX : ∀ i, P (X i)=X i)
    (hp : 0<(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q G) (Q G)).re) (hαB : α≤B) (hgap : lam<α) (hη : 0≤η)
    (hritz : ∀ Y, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (L (P Y))).re≤lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (P Y)).re)
    (hres : ∀ Y,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (P Y)-P (L (P Y))) (L (P Y)-P (L (P Y)))).re≤
        η^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (P Y)).re)
    (hcap : ∀ Y, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re≤B*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re)
    (hband : ∀ Y, Q Y=Y → Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re) :
    max (((r:ℝ)-1+(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q G) (Q G)).re)*Qatlib.Concepts.GibbsSource.SpectralGeom.residualLeakageFactor (α-lam) (B-lam) η)
      ((r:ℝ)-(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace Q-1)-1+(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q G) (Q G)).re+
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace Q-1)*Qatlib.Concepts.GibbsSource.SpectralGeom.residualLeakageFactor (α-lam) (B-lam) η)≤
      ∑ i, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X i-Q (X i)) (X i-Q (X i))).re :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.source_blockResidual_subfamily_sharp_trace_leakage L P Q hL hP hQ hPP hQQ G X
    hG hPG horth hPX hp hαB hgap hη hritz hres hcap hband

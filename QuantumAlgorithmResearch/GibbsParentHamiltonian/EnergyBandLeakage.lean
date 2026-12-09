import QuantumAlgorithmResearch.GibbsParentHamiltonian.FusedProposalNorm
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapProjection
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingLocalFilter
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


/-! A true parent eigenvector cannot concentrate in a band whose centered
Rayleigh floor exceeds its eigenvalue. All norms are Hilbert--Schmidt norms. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ}

private theorem hsInner_self_as_real (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X = ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re X

private theorem hsInner_cauchy_sq (X Y : Operator D) :
    Complex.normSq (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X Y) ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re := by
  let x : EuclideanSpace ℂ (Fin D × Fin D) := WithLp.toLp 2 (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector X)
  let y : EuclideanSpace ℂ (Fin D × Fin D) := WithLp.toLp 2 (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector Y)
  have hi : inner ℂ x y = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X Y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector_hsInner X Y
  have hx : ‖x‖^2 = (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
    rw [PiLp.norm_sq_eq_of_L2,Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum]
    simp [x,Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector,Fintype.sum_prod_type,Complex.normSq_eq_norm_sq]
  have hy : ‖y‖^2 = (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re := by
    rw [PiLp.norm_sq_eq_of_L2,Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum]
    simp [y,Qatlib.Concepts.GibbsSource.SpectralGeom.sourceVector,Fintype.sum_prod_type,Complex.normSq_eq_norm_sq]
  have h := sq_le_sq₀ (norm_nonneg (inner ℂ x y)) (mul_nonneg (norm_nonneg x) (norm_nonneg y))
  rw [← hi, Complex.normSq_eq_norm_sq]
  calc
    _ ≤ (‖x‖*‖y‖)^2 := h.mpr (norm_inner_le_norm x y)
    _ = _ := by rw [mul_pow,hx,hy]

private theorem sourceProjection_pair
    (Q : Operator D →ₗ[ℂ] Operator D) (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q)
    (hQQ : ∀ X, Q (Q X) = Q X) (X Y : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q X) (Q Y) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q X) Y := by
  simpa only [hQQ] using (hQ (Q X) Y).symm

private theorem sourceProjection_pythagoras
    (Q : Operator D →ₗ[ℂ] Operator D) (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q)
    (hQQ : ∀ X, Q (Q X) = Q X) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Q X) (X-Q X)).re =
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re - (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q X) (Q X)).re := by
  have h1 : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q X) X = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q X) (Q X) := (sourceProjection_pair Q hQ hQQ X X).symm
  have h2 : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Q X) = Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q X) (Q X) := (hQ X X).symm.trans h1
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_left,Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right,Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right,h1,h2]
  simp only [Complex.sub_re]
  ring

private theorem hermGibbsRoot_normSq [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) (CFC.sqrt (hermGibbs H hH β))).re=1 := by
  have hg : (CFC.sqrt (hermGibbs H hH β))ᴴ=CFC.sqrt (hermGibbs H hH β) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have htr : Matrix.trace (hermGibbs H hH β)=1 := (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_isDensityOperator H hH β).2
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,hg,CFC.sqrt_mul_sqrt_self _ (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg,htr]
  rfl

/-- Every nonzero eigenvector of the original complete plain CKG parent
obeys the leakage bound, using the actual universal cap 1/√2. -/
theorem physicalCkgPlain_eigenvector_band_leakage {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β α lam : ℝ} (hβ : 0<β) (hlam : lam≠0)
    (P X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hP : P.IsHermitian) (hPP : P*P=P)
    (hcomm : P*CFC.sqrt (hermGibbs H hH β)=CFC.sqrt (hermGibbs H hH β)*P)
    (hp : 0<(Matrix.trace (hermGibbs H hH β*P)).re)
    (hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1)
    (heig : physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X=(lam:ℂ) • X)
    (hα : α≤1/Real.sqrt 2) (hgap : lam<α)
    (hband : ∀ Y, P*Y*P=Y → Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (Matrix.trace (hermGibbs H hH β*P)).re*((α-lam)/(1/Real.sqrt 2-lam)) ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-P*X*P) (X-P*X*P)).re := by
  have hm := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_gibbsMass (hermGibbs H hH β) P
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg hP hPP hcomm
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_eigenvector_centered_leakage
    (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression P)
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint P hP) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent P hPP)
    (CFC.sqrt (hermGibbs H hH β)) X (hermGibbsRoot_normSq H hH β) hX
    (physicalCkgPlainParent_eigenvector_orthogonal H hH β _ X
      (Complex.ofReal_ne_zero.mpr hlam) heig) (hm.symm ▸ hp) heig hα hgap
    (fun Z => by
      rw [←physicalCkgPlainEnergy_eq_parentOp]
      exact physicalCkgPlainEnergy_le_fusedCap hn H hH hβ Z)
    (fun Y hy ho => by
      rw [←physicalCkgPlainEnergy_eq_parentOp]
      exact hband Y hy ho)
  rw [hm] at h
  exact h

/-- The damped parent has the same cap and the same two-leg Gibbs mass. -/
theorem physicalCkgDamped_eigenvector_band_leakage {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β α lam : ℝ} (hβ : 0<β) (hlam : lam≠0)
    (P X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hP : P.IsHermitian) (hPP : P*P=P)
    (hcomm : P*CFC.sqrt (hermGibbs H hH β)=CFC.sqrt (hermGibbs H hH β)*P)
    (hp : 0<(Matrix.trace (hermGibbs H hH β*P)).re)
    (hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1)
    (heig : physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X=(lam:ℂ) • X)
    (hα : α≤1/Real.sqrt 2) (hgap : lam<α)
    (hband : ∀ Y, P*Y*P=Y → Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      α*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (Matrix.trace (hermGibbs H hH β*P)).re*((α-lam)/(1/Real.sqrt 2-lam)) ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-P*X*P) (X-P*X*P)).re := by
  have hm := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_gibbsMass (hermGibbs H hH β) P
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β).posSemidef.nonneg hP hPP hcomm
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_eigenvector_centered_leakage
    (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression P)
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint P hP) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent P hPP)
    (CFC.sqrt (hermGibbs H hH β)) X (hermGibbsRoot_normSq H hH β) hX
    (physicalCkgDampedParent_eigenvector_orthogonal H hH β _ X
      (Complex.ofReal_ne_zero.mpr hlam) heig) (hm.symm ▸ hp) heig hα hgap
    (fun Z => by
      rw [←physicalCkgDampedEnergy_eq_parentOp]
      exact physicalCkgDampedEnergy_le_fusedCap hn H hH hβ Z)
    (fun Y hy ho => by
      rw [←physicalCkgDampedEnergy_eq_parentOp]
      exact hband Y hy ho)
  rw [hm] at h
  exact h


/-- An actual HS-normalized lowest plain excitation, obtained from the
existing full positive eigenvalue list, with certified spectral-band leakage. -/
theorem physicalLocalPauliCkgPlainPositiveGap_band_leakage {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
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
      (Matrix.trace (hermGibbs H hH β*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re *
        ((α-physicalLocalPauliCkgPlainPositiveGap n H hH β)/
          (1/Real.sqrt 2-physicalLocalPauliCkgPlainPositiveGap n H hH β)) ≤
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
          (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  let hL := physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  obtain ⟨i,_,hi⟩ := physicalLocalPauliCkgPlainPositiveGap_attained hn H hH hβ
  let X := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i
  have hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1 := by
    rw [sourceEigenoperator_hsInner_self L hL i]
    rfl
  have heig : L X=(physicalLocalPauliCkgPlainPositiveGap n H hH β:ℂ) • X := by
    rw [←hi]
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply L hL i
  refine ⟨X,hX,heig,?_⟩
  exact physicalCkgPlain_eigenvector_band_leakage hn H hH hβ
    (physicalLocalPauliCkgPlainPositiveGap_pos hn H hH hβ).ne'
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S) X (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S) (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_commute_gibbsRoot H hH β S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass_pos H hH β S hS) hX heig hα hgap hband


/-- An actual HS-normalized lowest damped excitation, obtained from the
existing full positive eigenvalue list, with certified spectral-band leakage. -/
theorem physicalLocalPauliCkgDampedPositiveGap_band_leakage {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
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
      (Matrix.trace (hermGibbs H hH β*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re *
        ((α-physicalLocalPauliCkgDampedPositiveGap n H hH β)/
          (1/Real.sqrt 2-physicalLocalPauliCkgDampedPositiveGap n H hH β)) ≤
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)
          (X-Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S*X*Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S)).re := by
  let L := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  let hL := physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  obtain ⟨i,_,hi⟩ := physicalLocalPauliCkgDampedPositiveGap_attained hn H hH hβ
  let X := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i
  have hX : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re=1 := by
    rw [sourceEigenoperator_hsInner_self L hL i]
    rfl
  have heig : L X=(physicalLocalPauliCkgDampedPositiveGap n H hH β:ℂ) • X := by
    rw [←hi]
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply L hL i
  refine ⟨X,hX,heig,?_⟩
  exact physicalCkgDamped_eigenvector_band_leakage hn H hH hβ
    (physicalLocalPauliCkgDampedPositiveGap_pos hn H hH hβ).ne'
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH S) X (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH S) (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_commute_gibbsRoot H hH β S)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_gibbsMass_pos H hH β S hS) hX heig hα hgap hband

end QuantumAlgorithmResearch.GibbsParentHamiltonian

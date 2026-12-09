import QuantumAlgorithmResearch.GibbsParentHamiltonian.CenteredResidualProjection
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.BlockSpectralCertification
import Qatlib.Concepts.GibbsSource.SpectralGeom.CenteredResidualProjection
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


/-! Complete literal consumers, genuine complex trial coordinates, and
boundary countermodels for centered residual projection certification. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests

private def lowerMode : Operator 2 := matUnit 0 1 1
private def targetMode : Operator 2 := matUnit 1 0 1
private def upperMode : Operator 2 := matUnit 1 1 1

private noncomputable def actualParent : Operator 2 →ₗ[ℂ] Operator 2 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode+(2:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne targetMode+
    (10:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne upperMode

private noncomputable def tiltedTrial : Operator 2 :=
  ((3/5:ℝ):ℂ) • lowerMode+((4/5:ℝ):ℂ) • targetMode

private noncomputable def tiltedProjection : Operator 2 →ₗ[ℂ] Operator 2 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne tiltedTrial

private noncomputable def pairProjection : Operator 2 →ₗ[ℂ] Operator 2 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode+Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne targetMode

private theorem actualParent_selfAdjoint : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint actualParent := by
  intro X Y
  simp only [actualParent, LinearMap.add_apply, LinearMap.smul_apply,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, star_ofNat]
  have hW (W : Operator 2) :
      Matrix.trace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne W X).conjTranspose*Y)=
        Matrix.trace (X.conjTranspose*Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne W Y) :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint W X Y
  rw [hW lowerMode, hW targetMode, hW upperMode]

private theorem tiltedTrial_norm : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner tiltedTrial tiltedTrial).re=1 := by
  norm_num [tiltedTrial, lowerMode, targetMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- The centered square contains the lower-side residual of this actual
four-coordinate self-adjoint parent. -/
theorem gcrr_actualCenteredResidual :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (actualParent tiltedTrial-(2:ℂ) • tiltedTrial)
      (actualParent tiltedTrial-(2:ℂ) • tiltedTrial)).re=9/25 := by
  norm_num [actualParent, tiltedTrial, lowerMode, targetMode, upperMode,
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- The complete projector difference reaches the residual-angle constant. -/
theorem gcrr_actualProjectionDifference :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (tiltedProjection lowerMode-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne targetMode lowerMode)
      (tiltedProjection lowerMode-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne targetMode lowerMode)).re=9/25 := by
  norm_num [tiltedProjection, tiltedTrial, lowerMode, targetMode,
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- Using only the upper exterior distance eight gives a false bound. -/
theorem gcrr_upperExteriorOnly_rejected :
    ¬ (∀ X : Operator 2,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (tiltedProjection X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne targetMode X)
        (tiltedProjection X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne targetMode X)).re ≤
          (((3/5:ℝ)/8)^2)*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) := by
  intro h
  have hf := h lowerMode
  rw [gcrr_actualProjectionDifference] at hf
  norm_num [lowerMode, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply] at hf

private theorem pairProjection_apply (X : Operator 2) :
    pairProjection X=X 0 1 • lowerMode+X 1 0 • targetMode := by
  simp [pairProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, lowerMode, targetMode, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left]

private theorem pairProjection_idempotent (X : Operator 2) :
    pairProjection (pairProjection X)=pairProjection X := by
  simp [pairProjection_apply, lowerMode, targetMode, matUnit_apply]

/-- A proper inclusion has zero directed residual but a nonzero reverse angle. -/
theorem gcrr_rankMismatch_forwardZero (X : Operator 2) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode X-
      pairProjection (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode X)=0 := by
  simp [pairProjection_apply, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, lowerMode, targetMode,
    Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply]

theorem gcrr_rankMismatch_rejectsZeroDifference :
    ¬ (∀ X : Operator 2,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode X-pairProjection X)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode X-pairProjection X)).re≤0) := by
  intro h
  have hf := h targetMode
  norm_num [pairProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, lowerMode, targetMode,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two] at hf

private noncomputable def nonorthogonalCoordinates :
    (Fin 2 → ℂ) →ₗ[ℂ] Operator 2 where
  toFun v := v 0 • lowerMode+(v 0+2*v 1) • targetMode
  map_add' u v := by
    ext i j
    simp only [Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  map_smul' c v := by
    ext i j
    simp only [Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

private theorem nonorthogonalCoordinates_apply (v : Fin 2 → ℂ) :
    nonorthogonalCoordinates v=v 0 • lowerMode+(v 0+2*v 1) • targetMode := rfl

private theorem nonorthogonalCoordinates_injective :
    Function.Injective nonorthogonalCoordinates := by
  intro u v h
  have h0 := congrArg (fun X : Operator 2 => X 0 1) h
  have h1 := congrArg (fun X : Operator 2 => X 1 0) h
  simp [nonorthogonalCoordinates_apply, lowerMode, targetMode, matUnit_apply] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · change u 1=v 1
    linear_combination (1/2:ℂ)*h1-(1/2:ℂ)*h0

private theorem nonorthogonalCoordinates_range :
    LinearMap.range nonorthogonalCoordinates=LinearMap.range pairProjection := by
  apply le_antisymm
  · rintro X ⟨v, rfl⟩
    refine ⟨nonorthogonalCoordinates v, ?_⟩
    simp [pairProjection_apply, nonorthogonalCoordinates_apply,
      lowerMode, targetMode, matUnit_apply]
  · rintro X ⟨Y, rfl⟩
    refine ⟨![Y 0 1, (Y 1 0-Y 0 1)/2], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonorthogonalCoordinates_apply, pairProjection_apply,
        lowerMode, targetMode, matUnit_apply]
    ring

/-- The coordinates are genuinely nonorthogonal, including complex inputs. -/
theorem gcrr_nonorthogonalComplex_coordinates :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (nonorthogonalCoordinates ![1,0]) (nonorthogonalCoordinates ![0,1])=2 ∧
      nonorthogonalCoordinates ![Complex.I,0]=
        Complex.I • (lowerMode+targetMode) := by
  constructor
  · norm_num [nonorthogonalCoordinates_apply, lowerMode, targetMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,
      matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [nonorthogonalCoordinates_apply, smul_add]

/-- The actual centered-square form is consumed in arbitrary complex coordinates. -/
theorem gcrr_centeredSquare_coordinates
    {D : ℕ} (L P : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hPP : ∀ X, P (P X)=P X)
    (G : Operator D) (hPG : P G=0)
    (hker : ∀ Z, L Z=0 → ∃ a : ℂ, Z=a • G)
    {r : ℕ} (F : (Fin r → ℂ) →ₗ[ℂ] Operator D) (hF : Function.Injective F)
    (hspan : LinearMap.range F=LinearMap.range P)
    (S : Finset (Fin D × Fin D)) (hcount : S.card=r)
    {c ρ d : ℝ} (hρ : 0≤ρ) (hd : 0<d) (hsmall : ρ<d)
    (hsep : ∀ i, i ∉ S → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠0 →
      d^2 ≤ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i-c)^2)
    (hres : ∀ v, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v)
      (L (L (F v)-(c:ℂ) • F v)-(c:ℂ) • (L (F v)-(c:ℂ) • F v))).re ≤
        ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re)
    (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)
      (P X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)).re ≤
        (ρ/d)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_projection_certificate L P hL hP hPP G hPG hker
    F hF hspan S hcount hρ hd hsmall hsep _ X
  intro v
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_square_form L hL]
  exact hres v

/-- Full literal physical plain projection and energy-band trace consumer. -/
theorem gcrr_physicalPlain_literal
    {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0<β)
    (P : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hPP : ∀ X, P (P X)=P X)
    (hPG : P (CFC.sqrt (hermGibbs H hH β))=0)
    {r : ℕ} (F : (Fin r → ℂ) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hF : Function.Injective F) (hspan : LinearMap.range F=LinearMap.range P)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))
    (hcount : S.card=r) {c ρ d : ℝ}
    (hρ : 0≤ρ) (hd : 0<d) (hsmall : ρ<d)
    (hsep : ∀ i, i ∉ S →
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i≠0 →
      d^2 ≤ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i-c)^2)
    (hres : ∀ v,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)).re ≤
      ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) :
    let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hL := physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    (∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)
      (P X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)).re ≤ (ρ/d)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) ∧
    ∀ B : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)),
      |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp P)-
        Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S))| ≤ (ρ/d)*(B.card:ℝ)^2 :=
  physicalLocalPauliCkgPlain_centeredResidual_projection_and_trace hn H hH hβ P hP hPP hPG
    F hF hspan S hcount hρ hd hsmall hsep hres

/-- Full literal physical damped projection and energy-band trace consumer. -/
theorem gcrr_physicalDamped_literal
    {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0<β)
    (P : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hPP : ∀ X, P (P X)=P X)
    (hPG : P (CFC.sqrt (hermGibbs H hH β))=0)
    {r : ℕ} (F : (Fin r → ℂ) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hF : Function.Injective F) (hspan : LinearMap.range F=LinearMap.range P)
    (S : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))
    (hcount : S.card=r) {c ρ d : ℝ}
    (hρ : 0≤ρ) (hd : 0<d) (hsmall : ρ<d)
    (hsep : ∀ i, i ∉ S →
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i≠0 →
      d^2 ≤ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i-c)^2)
    (hres : ∀ v,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)).re ≤
      ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) :
    let L := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hL := physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    (∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)
      (P X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)).re ≤ (ρ/d)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) ∧
    ∀ B : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)),
      |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp P)-
        Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S))| ≤ (ρ/d)*(B.card:ℝ)^2 :=
  physicalLocalPauliCkgDamped_centeredResidual_projection_and_trace hn H hH hβ P hP hPP hPG
    F hF hspan S hcount hρ hd hsmall hsep hres

/-- Exact residual zero identifies the whole actual spectral projection. -/
theorem gcrr_zeroResidual {D r : ℕ}
    (L P : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hPP : ∀ X, P (P X)=P X)
    (G : Operator D) (hPG : P G=0)
    (hker : ∀ Z, L Z=0 → ∃ a : ℂ, Z=a • G)
    (F : (Fin r → ℂ) →ₗ[ℂ] Operator D) (hF : Function.Injective F)
    (hspan : LinearMap.range F=LinearMap.range P)
    (S : Finset (Fin D × Fin D)) (hcount : S.card=r)
    {c d : ℝ} (hd : 0<d)
    (hsep : ∀ i, i ∉ S → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠0 →
      d^2 ≤ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i-c)^2)
    (hres : ∀ v, L (F v)=(c:ℂ) • F v) :
    P=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S := by
  have hclose := Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_projection_certificate L P hL hP hPP G hPG
    hker F hF hspan S hcount (ρ:=0) le_rfl hd hd hsep
    (fun v => by rw [hres v]; simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner])
  ext X i j
  have hz : P X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X=0 := by
    by_contra hne
    have hp := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos hne
    have hc := hclose X
    norm_num at hc
    linarith
  exact congrFun (congrFun (sub_eq_zero.mp hz) i) j

/-- A common cluster scale cancels in the certified rational angle budget. -/
theorem gcrr_sixMode_rationalBudget {D : ℕ}
    (L P : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hPP : ∀ X, P (P X)=P X)
    (G : Operator D) (hPG : P G=0)
    (hker : ∀ Z, L Z=0 → ∃ a : ℂ, Z=a • G)
    (F : (Fin 6 → ℂ) →ₗ[ℂ] Operator D) (hF : Function.Injective F)
    (hspan : LinearMap.range F=LinearMap.range P)
    (S : Finset (Fin D × Fin D)) (hcount : S.card=6)
    {c s : ℝ} (hs : 0<s)
    (hsep : ∀ i, i ∉ S → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠0 →
      (s/20)^2 ≤ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i-c)^2)
    (hres : ∀ v, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (F v)-(c:ℂ) • F v)
      (L (F v)-(c:ℂ) • F v)).re ≤ (s/1000000)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re)
    (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)
      (P X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)).re ≤
        (1/50000:ℝ)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  have hclose := Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_projection_certificate L P hL hP hPP G hPG
    hker F hF hspan S hcount (ρ:=s/1000000) (d:=s/20)
    (by positivity) (by positivity) (by linarith) hsep hres X
  have hr : (s/1000000)/(s/20)=(1/50000:ℝ) := by
    field_simp
    ring
  simpa only [hr] using hclose


private theorem pairProjection_selfAdjoint : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint pairProjection := by
  intro X Y
  simp only [pairProjection, LinearMap.add_apply, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.conjTranspose_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  exact congrArg₂ (·+·) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint lowerMode X Y)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint targetMode X Y)

/-- The actual four-dimensional source map has the three exterior/target levels. -/
theorem gcrr_actualParent_levels :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint actualParent ∧
      actualParent lowerMode=lowerMode ∧
      actualParent targetMode=(2:ℂ) • targetMode ∧
      actualParent upperMode=(10:ℂ) • upperMode ∧
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner tiltedTrial tiltedTrial).re=1 := by
  refine ⟨actualParent_selfAdjoint, ?_, ?_, ?_, tiltedTrial_norm⟩ <;>
    simp [actualParent, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, lowerMode, targetMode, upperMode,
      Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply]

/-- Both ranges in the zero-angle countermodel have their actual unequal ranks. -/
theorem gcrr_rankMismatch_dimensions :
    Module.finrank ℂ (LinearMap.range (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode))=1 ∧
      Module.finrank ℂ (LinearMap.range pairProjection)=2 := by
  have hsingle (X : Operator 2) :
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode X := by
    simp [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, lowerMode, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply]
  have ht1 := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_eq_finrank_range (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode) hsingle
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_rankOne] at ht1
  norm_num [lowerMode, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply] at ht1
  have hadd : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace pairProjection=
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode)+Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne targetMode) := by
    simp [pairProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix, Matrix.trace,
      Finset.sum_add_distrib]
  have ht2 := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_eq_finrank_range pairProjection pairProjection_idempotent
  rw [hadd, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_rankOne, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_rankOne] at ht2
  norm_num [lowerMode, targetMode, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply] at ht2
  exact ⟨by exact_mod_cast ht1.symm, by exact_mod_cast ht2.symm⟩

/-- An actual injective triangular complex coordinate map feeds the full
certificate with its actual nonorthogonal coordinate Gram. -/
theorem gcrr_nonorthogonalComplex_certificate
    (L : Operator 2 →ₗ[ℂ] Operator 2) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (hker : ∀ Z, L Z=0 → ∃ a : ℂ, Z=a • matUnit 0 0 1)
    (S : Finset (Fin 2 × Fin 2)) (hcount : S.card=2)
    {c ρ d : ℝ} (hρ : 0≤ρ) (hd : 0<d) (hsmall : ρ<d)
    (hsep : ∀ i, i ∉ S → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠0 →
      d^2 ≤ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i-c)^2)
    (hres : ∀ v : Fin 2 → ℂ,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (L (nonorthogonalCoordinates v)-(c:ℂ) • nonorthogonalCoordinates v)
        (L (nonorthogonalCoordinates v)-(c:ℂ) • nonorthogonalCoordinates v)).re ≤
      ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (nonorthogonalCoordinates v) (nonorthogonalCoordinates v)).re)
    (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (pairProjection X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)
      (pairProjection X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S X)).re ≤
        (ρ/d)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_projection_certificate L pairProjection hL
    pairProjection_selfAdjoint pairProjection_idempotent (matUnit 0 0 1)
    (by simp [pairProjection_apply, lowerMode, targetMode, matUnit_apply]) hker
    nonorthogonalCoordinates nonorthogonalCoordinates_injective
    nonorthogonalCoordinates_range S hcount hρ hd hsmall hsep hres X

/-- The compressed trace is computed on the same actual tilted projection. -/
theorem gcrr_actualCompressedTrace :
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode).comp tiltedProjection)-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne lowerMode).comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne targetMode))|=9/25 := by
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_comp_comm, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_comp_rankOne, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_comp_rankOne]
  norm_num [tiltedProjection, tiltedTrial, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, lowerMode, targetMode,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]


/-- The genuine coordinate Gram retains its off-diagonal correlation. -/
theorem gcrr_nonorthogonalGram (v : Fin 2 → ℂ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (nonorthogonalCoordinates v) (nonorthogonalCoordinates v)).re =
      Complex.normSq (v 0)+Complex.normSq (v 0+2*v 1) := by
  simp [nonorthogonalCoordinates_apply, lowerMode, targetMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,
    matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Every complex trial coordinate has radius exactly one half about three halves. -/
theorem gcrr_nonorthogonalCenteredResidual (v : Fin 2 → ℂ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)
      (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)).re =
        (1/2:ℝ)^2*(Complex.normSq (v 0)+Complex.normSq (v 0+2*v 1)) := by
  simp [actualParent, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, nonorthogonalCoordinates_apply,
    lowerMode, targetMode, upperMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im]
  ring

/-- The actual compressed centered square equals the radius squared times
the actual coordinate Gram for this nonorthogonal complex family. -/
theorem gcrr_nonorthogonalCenteredSquare (v : Fin 2 → ℂ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (nonorthogonalCoordinates v)
      (actualParent
        (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)-
      (3/2:ℂ) •
        (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v))).re =
          (1/2:ℝ)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (nonorthogonalCoordinates v)
            (nonorthogonalCoordinates v)).re := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_square_form actualParent actualParent_selfAdjoint
    (3/2) (nonorthogonalCoordinates v)
  norm_num only [Complex.ofReal_div, Complex.ofReal_ofNat] at h
  rw [← h, gcrr_nonorthogonalCenteredResidual, gcrr_nonorthogonalGram]

/-- Replacing the coordinate Gram by the identity loses the valid residual bound. -/
theorem gcrr_identityGram_rejected :
    ¬ (∀ v : Fin 2 → ℂ,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)
        (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)).re ≤
          (1/2:ℝ)^2*(Complex.normSq (v 0)+Complex.normSq (v 1))) := by
  intro h
  have hf := h ![1,0]
  rw [gcrr_nonorthogonalCenteredResidual] at hf
  norm_num at hf

#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_normSq
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_square_form
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_centeredResidual_square_bound
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_equalRank_projection_reverse
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_equalRank_projection_difference
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_projection_certificate
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_projection_difference_trace_bound
#print axioms physicalLocalPauliCkgPlain_centeredResidual_projection_and_trace
#print axioms physicalLocalPauliCkgDamped_centeredResidual_projection_and_trace
#print axioms gcrr_actualCenteredResidual
#print axioms gcrr_upperExteriorOnly_rejected
#print axioms gcrr_rankMismatch_rejectsZeroDifference
#print axioms gcrr_nonorthogonalComplex_certificate
#print axioms gcrr_zeroResidual
#print axioms gcrr_sixMode_rationalBudget


#print axioms gcrr_nonorthogonalCenteredSquare
#print axioms gcrr_identityGram_rejected

end QuantumAlgorithmResearchTests

import QuantumAlgorithmResearch.GibbsParentHamiltonian.BlockSpectralCertification
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.BlockSpectralCertification
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-! Complete-type consumers and boundary regressions for block spectral certification. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests

/-- An invariant trial block has zero residual and retains its full Ritz floor. -/
theorem gbsr_zeroResidual {D : ℕ} (hD : 1 < D)
    (L P : Operator D →ₗ[ℂ] Operator D)
    (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P)
    (hPP : ∀ Y, P (P Y)=P Y) (G : Operator D)
    (hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1) (hLG : L G=0) (hPG : P G=0)
    {θ lam μ t : ℝ} (hθ : 0 < θ) (hθμ : θ ≤ μ)
    (hlt : lam<t) (htμ : t<μ)
    (hritzLower : ∀ Y, θ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (P Y)).re ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (L (P Y))).re)
    (hritzUpper : ∀ Y, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (L (P Y))).re ≤
      lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (P Y)).re)
    (hinvariant : ∀ Y, L (P Y)=P (L (P Y)))
    (hcomp : ∀ Y, P Y=0 → Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0 →
      μ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re) :
    θ ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL ∧
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t).card=Module.finrank ℂ (LinearMap.range P) := by
  have hres (Y : Operator D) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (P Y)-P (L (P Y))) (L (P Y)-P (L (P Y)))).re ≤
        (0:ℝ)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (P Y)).re := by
    have hr : L (P Y)-P (L (P Y))=0 := sub_eq_zero.mpr (hinvariant Y)
    rw [hr]
    simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
  have hbudget : (0:ℝ)^2 ≤ (θ-θ)*(μ-θ) := by simp
  exact ⟨(Qatlib.Concepts.GibbsSource.SpectralGeom.source_blockResidual_positiveGap hD L P hL hP hPP G hG hLG hPG
      hθ le_rfl hθμ le_rfl hbudget hritzLower hres hcomp).2,
    Qatlib.Concepts.GibbsSource.SpectralGeom.source_blockResidual_lowSpectral_count L P hL hP hPP G hG hLG hPG
      hθ le_rfl hθμ le_rfl hbudget hlt htμ hritzLower hritzUpper hres hcomp⟩

/-- The closed budget includes coincident floors when the residual vanishes. -/
example (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2*(0:ℝ)*Real.sqrt (p*q) ≤ 0*p+0*q :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.block_residual_young le_rfl le_rfl le_rfl hp hq (by norm_num)

/-- Positivity of an actual lifted form supplies the complementary floor. -/
example {D : ℕ} (L P : Operator D →ₗ[ℂ] Operator D)
    (G : Operator D) (μ ζ : ℝ)
    (hlift : ∀ Y, 0 ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y-(μ:ℂ) • Y+((μ+1:ℝ):ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne G Y+
        (ζ:ℂ) • P Y)).re) :
    ∀ Y, P Y=0 → Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0 →
      μ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.source_complement_floor_of_lift L P G μ ζ hlift

private def fixtureGround : Operator 2 := matUnit 0 0 1
private def fixtureZero : Operator 2 := matUnit 0 1 1
private def fixtureHigh : Operator 2 := matUnit 1 0 1

private noncomputable def fixtureParent : Operator 2 →ₗ[ℂ] Operator 2 :=
  LinearMap.id-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne fixtureGround-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne fixtureZero

private theorem fixture_selfAdjoint : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint fixtureParent := by
  intro X Y
  simp only [fixtureParent, LinearMap.sub_apply, LinearMap.id_apply,
    Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right]
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint fixtureGround, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint fixtureZero]

private theorem fixture_ground_norm : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner fixtureGround fixtureGround).re=1 := by
  norm_num [fixtureGround, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply]

private theorem fixture_parent_ground : fixtureParent fixtureGround=0 := by
  simp [fixtureParent, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, fixtureGround, fixtureZero,
    Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply]

private theorem fixture_zero_norm : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner fixtureZero fixtureZero).re=1 := by
  norm_num [fixtureZero, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply]

private theorem fixture_ground_orthogonal : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner fixtureGround fixtureZero=0 := by
  norm_num [fixtureGround, fixtureZero, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply]

private theorem fixture_zero_fixed : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne fixtureZero fixtureZero=fixtureZero := by
  simp [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, fixtureZero, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply]

private theorem fixture_parent_zero : fixtureParent fixtureZero=0 := by
  change fixtureZero-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne fixtureGround fixtureZero-
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne fixtureZero fixtureZero=0
  have hzero : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne fixtureGround fixtureZero = 0 := by
    change Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner fixtureGround fixtureZero • fixtureGround = 0
    rw [fixture_ground_orthogonal, zero_smul]
  rw [fixture_zero_fixed, hzero, sub_zero, sub_self]

/-- The extra zero direction lies inside the trial space and violates its lower Ritz input. -/
theorem gbsr_extraZero_inTrial_rejectsRitz :
    ¬ (∀ Y : Operator 2,
      (1:ℝ)*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne fixtureZero Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne fixtureZero Y)).re ≤
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne fixtureZero Y)
          (fixtureParent (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne fixtureZero Y))).re) := by
  intro h
  have hz := h fixtureZero
  rw [fixture_zero_fixed, fixture_parent_zero, fixture_zero_norm] at hz
  norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner] at hz

/-- Moving that zero direction outside the trial space violates the complementary floor. -/
theorem gbsr_extraZero_outsideTrial_rejectsComplement :
    ¬ (∀ Y : Operator 2, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne fixtureHigh Y=0 →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner fixtureGround Y=0 →
      (1:ℝ)*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (fixtureParent Y)).re) := by
  intro h
  have hp : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne fixtureHigh fixtureZero=0 := by
    simp [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, fixtureHigh, fixtureZero, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply]
  have hz := h fixtureZero hp fixture_ground_orthogonal
  rw [fixture_parent_zero, fixture_zero_norm] at hz
  norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner] at hz

/-- The countermodel is an actual self-adjoint source map with an extra zero mode. -/
example : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint fixtureParent ∧ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner fixtureGround fixtureGround).re=1 ∧
    fixtureParent fixtureGround=0 ∧ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner fixtureZero fixtureZero).re=1 ∧
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner fixtureGround fixtureZero=0 ∧ fixtureParent fixtureZero=0 :=
  ⟨fixture_selfAdjoint, fixture_ground_norm, fixture_parent_ground, fixture_zero_norm,
    fixture_ground_orthogonal, fixture_parent_zero⟩

private theorem zeroSelfAdjoint : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (0 : Operator 1 →ₗ[ℂ] Operator 1) := by
  intro X Y
  simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]

/-- In dimension one the zero parent has no positive spectrum, so its gap object is zero. -/
theorem gbsr_emptyPositiveBoundary :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (0 : Operator 1 →ₗ[ℂ] Operator 1) zeroSelfAdjoint=0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_eq_zero_of_empty
  intro h
  obtain ⟨i, hi⟩ := (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_iff _ zeroSelfAdjoint).mp h
  have hmat : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix (0 : Operator 1 →ₗ[ℂ] Operator 1)=0 :=
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_eq_zero_iff _).mpr rfl
  have heig : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (0 : Operator 1 →ₗ[ℂ] Operator 1) zeroSelfAdjoint=0 :=
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix_isHermitian _ zeroSelfAdjoint).eigenvalues_eq_zero_iff.mpr hmat
  have hi0 : (0:ℝ)<0 := by simpa only [heig, Pi.zero_apply] using hi
  exact lt_irrefl 0 hi0

/-- Exact rational six-mode data certify the actual gap and actual low multiplicity. -/
theorem gbsr_sixMode_parameters {D : ℕ} (hD : 1 < D)
    (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (G : Operator D) (hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1) (hLG : L G=0)
    (X : Fin 6 → Operator D)
    (horth : ∀ i j, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X i) (X j)=if i=j then 1 else 0)
    (hGX : ∀ i, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G (X i)=0) {s : ℝ} (hs : 0 < s)
    (hritzLower : ∀ Y, (((29535569582984:ℝ)/10^13)*s)*
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re ≤
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y))).re)
    (hritzUpper : ∀ Y,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y))).re ≤
        (((39:ℝ)/10)*s)*
          (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re)
    (hres : ∀ Y,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)))
        (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)))).re ≤
        (((4:ℝ)/10^6)*s)^2*
          (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re)
    (hcomp : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y=0 → Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0 →
      (((51:ℝ)/10)*s)*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re) :
    (∀ Y, L Y=0 ↔ ∃ c : ℂ, Y=c • G) ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (fun Y => (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re) G (((295355695829:ℝ)/10^11)*s) ∧
      ((295355695829:ℝ)/10^11)*s ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL ∧
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL (4*s)).card=6 := by
  obtain ⟨hγ, hθ, hμ, hη, hbudget⟩ := Qatlib.Concepts.GibbsSource.SpectralGeom.block_sixMode_rootfree_budget hs
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.source_blockResidual_family_certificate hD L hL G hG hLG X horth hGX
    hγ hθ hμ hη hbudget (by nlinarith only [hs]) (by nlinarith only [hs])
    hritzLower hritzUpper hres hcomp

/-- The literal complete original plain CKG consumer fixes every input and conclusion. -/
theorem gbsr_completePlain {n r : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β θ lam μ γ η t : ℝ} (X : Fin r → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (horth : ∀ i j, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X i) (X j)=if i=j then 1 else 0)
    (hGX : ∀ i, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) (X i)=0)
    (hγ : 0 < γ) (hθ : γ ≤ θ) (hμ : γ ≤ μ) (hη : 0 ≤ η)
    (hbudget : η^2 ≤ (θ-γ)*(μ-γ)) (hlt : lam<t) (htμ : t<μ)
    (hritzLower : ∀ Y, θ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re ≤
        physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y))
    (hritzUpper : ∀ Y,
      physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) ≤
        lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re)
    (hres : ∀ Y,
      let P := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X
      let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (P Y)-P (L (P Y))) (L (P Y)-P (L (P Y)))).re ≤
        η^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (P Y)).re)
    (hcomp : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y=0 →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      μ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (∀ Y, physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y=0 ↔
      ∃ c : ℂ, Y=c • CFC.sqrt (hermGibbs H hH β)) ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (CFC.sqrt (hermGibbs H hH β)) γ ∧
      γ ≤ physicalLocalPauliCkgPlainPositiveGap n H hH β ∧
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) t).card=r :=
  physicalCkgPlain_block_spectral_certificate hn H hH X horth hGX hγ hθ hμ hη hbudget hlt htμ
    hritzLower hritzUpper hres hcomp

/-- The literal complete original damped CKG consumer fixes every input and conclusion. -/
theorem gbsr_completeDamped {n r : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β θ lam μ γ η t : ℝ} (X : Fin r → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (horth : ∀ i j, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X i) (X j)=if i=j then 1 else 0)
    (hGX : ∀ i, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) (X i)=0)
    (hγ : 0 < γ) (hθ : γ ≤ θ) (hμ : γ ≤ μ) (hη : 0 ≤ η)
    (hbudget : η^2 ≤ (θ-γ)*(μ-γ)) (hlt : lam<t) (htμ : t<μ)
    (hritzLower : ∀ Y, θ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re ≤
        physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y))
    (hritzUpper : ∀ Y,
      physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) ≤
        lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re)
    (hres : ∀ Y,
      let P := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X
      let L := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (P Y)-P (L (P Y))) (L (P Y)-P (L (P Y)))).re ≤
        η^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P Y) (P Y)).re)
    (hcomp : ∀ Y, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y=0 →
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      μ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (∀ Y, physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y=0 ↔
      ∃ c : ℂ, Y=c • CFC.sqrt (hermGibbs H hH β)) ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (CFC.sqrt (hermGibbs H hH β)) γ ∧
      γ ≤ physicalLocalPauliCkgDampedPositiveGap n H hH β ∧
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) t).card=r :=
  physicalCkgDamped_block_spectral_certificate hn H hH X horth hGX hγ hθ hμ hη hbudget hlt htμ
    hritzLower hritzUpper hres hcomp

end QuantumAlgorithmResearchTests

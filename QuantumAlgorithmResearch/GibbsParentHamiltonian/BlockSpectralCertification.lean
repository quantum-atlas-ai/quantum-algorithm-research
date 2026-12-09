import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.StdBasis
import QuantumAlgorithmResearch.GibbsParentHamiltonian.BlockResidualLeakage
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgPositiveGap
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.BlockSpectralCertification
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator


/-! Spectral certification from actual trial and complementary blocks.
The block assumptions imply full coercivity and the unique Gibbs line. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

private theorem block_ground_centering
    (L : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (G X : Operator D) (hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1) (hLG : L G=0) :
    let Y := X-Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G X • G
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0 ∧
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re=(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar G X ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re := by
  have hGG : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G=1 := by
    apply Complex.ext
    · simpa using hG
    · simpa using Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re G
  have hGX : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G (L X)=0 := by
    rw [← hL, hLG]
    simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]
  dsimp only
  constructor
  · simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, hGG, mul_one, sub_self]
  constructor
  · simp only [map_sub, map_smul, hLG, smul_zero, sub_zero,
      Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_left, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, hGX, mul_zero, sub_zero]
  · exact Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_normSq_ge X G (by linarith only [hG]) (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G X)

/-- The complete original plain CKG parent consumes actual trial-block data.
The Gibbs kernel, full form gap, actual positive gap and low multiplicity follow. -/
theorem physicalCkgPlain_block_spectral_certificate {n r : ℕ} (hn : 0 < n)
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
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) t).card=r := by
  let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  let G := CFC.sqrt (hermGibbs H hH β)
  have hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L :=
    physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1 := sourceGibbsRoot_normSq H hH β
  have hLG : L G=0 := physicalCkgPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hlow (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      θ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re ≤
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y))).re := by
    rw [← physicalCkgPlainEnergy_eq_parentOp]
    exact hritzLower Y
  have hupp (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y))).re ≤
        lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re := by
    rw [← physicalCkgPlainEnergy_eq_parentOp]
    exact hritzUpper Y
  have hcompl (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
      (hPY : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y=0) (hGY : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0) :
      μ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re := by
    rw [← physicalCkgPlainEnergy_eq_parentOp]
    exact hcomp Y hPY hGY
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_blockResidual_family_certificate (one_lt_localPauliDimension hn)
    L hL G hG hLG X horth hGX hγ hθ hμ hη hbudget hlt htμ hlow hupp hres hcompl
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
  intro Y
  rw [physicalCkgPlainEnergy_eq_parentOp]
  exact h.2.1 Y


/-- The complete original damped CKG parent consumes actual trial-block data.
The Gibbs kernel, full form gap, actual positive gap and low multiplicity follow. -/
theorem physicalCkgDamped_block_spectral_certificate {n r : ℕ} (hn : 0 < n)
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
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) t).card=r := by
  let L := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  let G := CFC.sqrt (hermGibbs H hH β)
  have hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L :=
    physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1 := sourceGibbsRoot_normSq H hH β
  have hLG : L G=0 := physicalCkgDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hlow (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      θ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re ≤
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y))).re := by
    rw [← physicalCkgDampedEnergy_eq_parentOp]
    exact hritzLower Y
  have hupp (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (L (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y))).re ≤
        lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y)).re := by
    rw [← physicalCkgDampedEnergy_eq_parentOp]
    exact hritzUpper Y
  have hcompl (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
      (hPY : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceFamilyProjection X Y=0) (hGY : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0) :
      μ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re := by
    rw [← physicalCkgDampedEnergy_eq_parentOp]
    exact hcomp Y hPY hGY
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_blockResidual_family_certificate (one_lt_localPauliDimension hn)
    L hL G hG hLG X horth hGX hγ hθ hμ hη hbudget hlt htμ hlow hupp hres hcompl
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
  intro Y
  rw [physicalCkgDampedEnergy_eq_parentOp]
  exact h.2.1 Y


end QuantumAlgorithmResearch.GibbsParentHamiltonian

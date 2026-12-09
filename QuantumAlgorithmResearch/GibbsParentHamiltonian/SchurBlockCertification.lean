import QuantumAlgorithmResearch.GibbsParentHamiltonian.BlockSpectralCertification
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.SchurBlockCertification


/-! An anisotropic Schur certificate retains the complete residual Gram form.
The lower pencil is tested on the actual trial space, including arbitrary
full-rank nonorthogonal coordinates. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

private theorem schur_hsInner_add_left (A B C : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (A+B) C=Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A C+Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner B C := by
  simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, add_mul, Matrix.trace_add]

private theorem schur_hsInner_add_right (A B C : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A (B+C)=Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A B+Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A C := by
  simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, mul_add, Matrix.trace_add]

/-- The original complete plain CKG parent consumes the full Schur
quadratic form in arbitrary injective trial coordinates. -/
theorem physicalCkgPlain_schur_spectral_certificate {n r : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β lam μ γ t : ℝ}
    (P : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hPP : ∀ X, P (P X)=P X)
    (hPG : P (CFC.sqrt (hermGibbs H hH β))=0)
    (F : (Fin r → ℂ) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hF : Function.Injective F) (hspan : LinearMap.range F=LinearMap.range P)
    (hγ : 0<γ) (hγμ : γ<μ) (hlt : lam<t) (htμ : t<μ)
    (hschur : ∀ v, v≠0 →
      let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (F v)-P (L (F v))) (L (F v)-P (L (F v)))).re <
        (μ-γ)*(physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-
          γ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re))
    (hritzUpper : ∀ v,
      physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v) ≤
        lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re)
    (hcomp : ∀ Y, P Y=0 → Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      μ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (∀ Y, physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y=0 ↔
      ∃ c : ℂ, Y=c • CFC.sqrt (hermGibbs H hH β)) ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (CFC.sqrt (hermGibbs H hH β)) γ ∧
      γ < physicalLocalPauliCkgPlainPositiveGap n H hH β ∧
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) t).card=r := by
  let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  let G := CFC.sqrt (hermGibbs H hH β)
  have hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L :=
    physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1 := sourceGibbsRoot_normSq H hH β
  have hLG : L G=0 := physicalCkgPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hs (v : Fin r → ℂ) (hv : v≠0) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (F v)-P (L (F v))) (L (F v)-P (L (F v)))).re <
        (μ-γ)*((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (L (F v))).re-γ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) := by
    rw [← physicalCkgPlainEnergy_eq_parentOp]
    exact hschur v hv
  have hu (v : Fin r → ℂ) : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (L (F v))).re ≤
      lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re := by
    rw [← physicalCkgPlainEnergy_eq_parentOp]
    exact hritzUpper v
  have hc (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hPY : P Y=0) (hGY : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0) :
      μ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re := by
    rw [← physicalCkgPlainEnergy_eq_parentOp]
    exact hcomp Y hPY hGY
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_schurResidual_strict_coordinate_certificate (one_lt_localPauliDimension hn)
    L P hL hP hPP G hG hLG hPG F hF hspan hγ hγμ hlt htμ hs hu hc
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
  intro Y
  rw [physicalCkgPlainEnergy_eq_parentOp]
  exact h.2.1 Y


/-- The original complete damped CKG parent consumes the full Schur
quadratic form in arbitrary injective trial coordinates. -/
theorem physicalCkgDamped_schur_spectral_certificate {n r : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β lam μ γ t : ℝ}
    (P : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hPP : ∀ X, P (P X)=P X)
    (hPG : P (CFC.sqrt (hermGibbs H hH β))=0)
    (F : (Fin r → ℂ) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hF : Function.Injective F) (hspan : LinearMap.range F=LinearMap.range P)
    (hγ : 0<γ) (hγμ : γ<μ) (hlt : lam<t) (htμ : t<μ)
    (hschur : ∀ v, v≠0 →
      let L := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (F v)-P (L (F v))) (L (F v)-P (L (F v)))).re <
        (μ-γ)*(physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-
          γ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re))
    (hritzUpper : ∀ v,
      physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v) ≤
        lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re)
    (hcomp : ∀ Y, P Y=0 → Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) Y=0 →
      μ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y) :
    (∀ Y, physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y=0 ↔
      ∃ c : ℂ, Y=c • CFC.sqrt (hermGibbs H hH β)) ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (CFC.sqrt (hermGibbs H hH β)) γ ∧
      γ < physicalLocalPauliCkgDampedPositiveGap n H hH β ∧
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) t).card=r := by
  let L := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  let G := CFC.sqrt (hermGibbs H hH β)
  have hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L :=
    physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hG : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G G).re=1 := sourceGibbsRoot_normSq H hH β
  have hLG : L G=0 := physicalCkgDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hs (v : Fin r → ℂ) (hv : v≠0) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (F v)-P (L (F v))) (L (F v)-P (L (F v)))).re <
        (μ-γ)*((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (L (F v))).re-γ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) := by
    rw [← physicalCkgDampedEnergy_eq_parentOp]
    exact hschur v hv
  have hu (v : Fin r → ℂ) : (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (L (F v))).re ≤
      lam*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re := by
    rw [← physicalCkgDampedEnergy_eq_parentOp]
    exact hritzUpper v
  have hc (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hPY : P Y=0) (hGY : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner G Y=0) :
      μ*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y Y).re ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner Y (L Y)).re := by
    rw [← physicalCkgDampedEnergy_eq_parentOp]
    exact hcomp Y hPY hGY
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_schurResidual_strict_coordinate_certificate (one_lt_localPauliDimension hn)
    L P hL hP hPP G hG hLG hPG F hF hspan hγ hγμ hlt htμ hs hu hc
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
  intro Y
  rw [physicalCkgDampedEnergy_eq_parentOp]
  exact h.2.1 Y

end QuantumAlgorithmResearch.GibbsParentHamiltonian

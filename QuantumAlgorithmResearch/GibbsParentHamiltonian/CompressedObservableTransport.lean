import QuantumAlgorithmResearch.GibbsParentHamiltonian.RankSensitiveTraceTransport
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.CompressedObservableTransport
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap


/-! Sharp transport of Rayleigh quotients and compressed observable spectra. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

private theorem compressed_hsInner_self_real (X : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X=((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re:ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re X

private theorem compressed_normSq_smul (c : ℂ) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (c • X) (c • X)).re=Complex.normSq c*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, ← mul_assoc,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Qatlib.Concepts.GibbsSource.FormAlgebra.ofReal_mul_re]

private theorem compressed_normSq_sub_comm (X Y : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-Y) (X-Y)).re=(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Y-X) (Y-X)).re := by
  rw [show X-Y=-(Y-X) by abel]
  change ((-(Y-X))ᴴ * -(Y-X)).trace.re=((Y-X)ᴴ * (Y-X)).trace.re
  rw [Matrix.conjTranspose_neg, neg_mul_neg]

private theorem compressed_prefix_card (N k : ℕ) (hk : k≤N) :
    (Finset.univ.filter (fun i : Fin N => i.val<k)).card=k := by
  classical
  have h : (Finset.univ.filter (fun i : Fin N => i.val<k)).card=
      (Finset.univ : Finset (Fin k)).card := by
    apply Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    · intro i hi
      exact Finset.mem_univ _
    · intro i _ j _ hij
      exact Fin.ext (congrArg (fun x : Fin k => x.val) hij)
    · intro j _
      refine ⟨⟨j.val, j.isLt.trans_le hk⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      · rfl
  simpa using h

/-- The original complete plain CKG parent certifies sharp counts, ordered
compressed eigenvalues, and lower partial sums in every self-adjoint observable. -/
theorem physicalLocalPauliCkgPlain_centeredResidual_compressedObservable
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
    (hsep : ∀ i, i∉S →
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i≠0 →
      d^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i-c)^2)
    (hres : ∀ v,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)
        (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)).re≤
      ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) :
    let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hL := physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceCompressedObservableTransport P (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S)
      hP (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_selfAdjoint L hL S) r (ρ/d) := by
  dsimp only
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_compressedObservable_certificate
    (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) P
    (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    hP hPP (CFC.sqrt (hermGibbs H hH β)) hPG
    (fun Z hZ => (physicalLocalPauliCkgPlainParentOp_eq_zero_iff hn H hH hβ Z).mp hZ)
    F hF hspan S hcount hρ hd hsmall hsep hres

/-- The original complete damped CKG parent certifies sharp counts, ordered
compressed eigenvalues, and lower partial sums in every self-adjoint observable. -/
theorem physicalLocalPauliCkgDamped_centeredResidual_compressedObservable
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
    (hsep : ∀ i, i∉S →
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i≠0 →
      d^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i-c)^2)
    (hres : ∀ v,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)
        (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (F v)-(c:ℂ) • F v)).re≤
      ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) :
    let L := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hL := physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceCompressedObservableTransport P (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S)
      hP (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_selfAdjoint L hL S) r (ρ/d) := by
  dsimp only
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_compressedObservable_certificate
    (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) P
    (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    hP hPP (CFC.sqrt (hermGibbs H hH β)) hPG
    (fun Z hZ => (physicalLocalPauliCkgDampedParentOp_eq_zero_iff hn H hH hβ Z).mp hZ)
    F hF hspan S hcount hρ hd hsmall hsep hres


end QuantumAlgorithmResearch.GibbsParentHamiltonian

import QuantumAlgorithmResearch.GibbsParentHamiltonian.LowSubspaceResidualTransport
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSubspaceResidualTransport
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity


open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ResidualTransport
open scoped BigOperators MatrixOrder ComplexOrder

/-! Independent literal consumers of the complete residual and actual source.
The finite CKG data remain explicit certified inputs. No test substitutes a
compressed parent for the original physical parent or deletes the Gibbs kernel. -/

/-- Rectangular complex blocks and a range-only lower bound. -/
example (A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
    (B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 3))
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (hA : ∀ z, 5 * ‖B z‖ ^ 2 ≤ (inner ℂ (B z) (A (B z))).re)
    (hT : ∀ z, (inner ℂ z (T z)).re ≤ 2 * ‖z‖ ^ 2) :
    ‖B‖ ≤ ‖A.comp B - B.comp T‖ / 3 := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_le_residual_div_of_range_coercive A B T (by norm_num : (2:ℝ)<5) hA hT
  norm_num at h ⊢
  exact h

/-- The norming singular vector is obtained, not an assumption on the input. -/
example (B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :
    ∃ z : EuclideanSpace ℂ (Fin 2), ‖z‖=1 ∧ ‖B z‖=‖B‖ ∧
      B.adjoint (B z) = ((‖B‖^2:ℝ):ℂ) • z :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.exists_norming_singular_vector B

/-- Full six-column residual into a complete sixteen-dimensional space. -/
example (K Q : EuclideanSpace ℂ (Fin 16) →L[ℂ] EuclideanSpace ℂ (Fin 16))
    (U : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ (Fin 16))
    (hQ : IsSelfAdjoint Q) (hQQ : ∀ x, Q (Q x)=Q x)
    (hcomm : ∀ x, K (Q x)=Q (K x))
    (hfloor : ∀ x, Q x=x → (51:ℝ)/10 * ‖x‖^2 ≤ (inner ℂ x (K x)).re)
    (hcap : ∀ z, (inner ℂ z (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression K U z)).re ≤ (39:ℝ)/10 * ‖z‖^2)
    (hres : ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialResidual K U‖ ≤ (1:ℝ)/250000) :
    ‖Q.comp U‖ ≤ (1:ℝ)/300000 := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trial_outside_norm_le K Q U hQ hQQ hcomm
    (by norm_num : (39:ℝ)/10 < 51/10) hfloor hcap hres
  norm_num at h ⊢
  exact h

/-- A zero complete residual forces the entire outside trial block to vanish. -/
example (K Q : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4))
    (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 4))
    (hQ : IsSelfAdjoint Q) (hQQ : ∀ x, Q (Q x)=Q x)
    (hcomm : ∀ x, K (Q x)=Q (K x))
    (hfloor : ∀ x, Q x=x → 2 * ‖x‖^2 ≤ (inner ℂ x (K x)).re)
    (hcap : ∀ z, (inner ℂ z (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression K U z)).re ≤ ‖z‖^2)
    (hres : Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialResidual K U=0) :
    Q.comp U=0 := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trial_outside_norm_le K Q U hQ hQQ hcomm
    (by norm_num : (1:ℝ)<2) hfloor
    (fun z => by simpa only [one_mul] using hcap z)
    (show ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialResidual K U‖ ≤ (0:ℝ) by simp [hres])
  have hz : ‖Q.comp U‖=0 := le_antisymm (by simpa using h) (norm_nonneg _)
  exact norm_eq_zero.mp hz

/-- No ambient-dimension factor appears when lifting an isometric block to
its actual orthogonal trial projector. -/
example (Q : EuclideanSpace ℂ (Fin 16) →L[ℂ] EuclideanSpace ℂ (Fin 16))
    (U : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ (Fin 16))
    (hU : ∀ z, ‖U z‖=‖z‖) (hbound : ‖Q.comp U‖ ≤ (1:ℝ)/300000) :
    IsSelfAdjoint (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U) ∧
      (∀ x, Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U x)=Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U x) ∧
      ‖Q.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U)‖ ≤ (1:ℝ)/300000 := by
  refine ⟨Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection_selfAdjoint U, Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection_idempotent U hU, ?_⟩
  rwa [Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_composed_trialProjection_eq Q U hU]

/-- The positive separation cannot be omitted, even for exact zero residual. -/
example :
    ¬ (‖ContinuousLinearMap.id ℂ ℂ‖ ≤
      ‖(0 : ℂ →L[ℂ] ℂ).comp (ContinuousLinearMap.id ℂ ℂ) -
        (ContinuousLinearMap.id ℂ ℂ).comp (0 : ℂ →L[ℂ] ℂ)‖ / ((0:ℝ)-0)) := by
  norm_num

/-- Extra zero modes violate the unique-kernel input in the full complex
matrix space; the off-diagonal matrix unit is an explicit witness. -/
example :
    ¬ (∀ X : Operator 2, (0 : Operator 2 →ₗ[ℂ] Operator 2) X=0 →
      ∃ c : ℂ, X=c • matUnit 0 0 1) := by
  intro h
  obtain ⟨c, hc⟩ := h (matUnit 0 1 1) rfl
  have h01 := congrArg (fun X : Operator 2 => X 0 1) hc
  norm_num [matUnit_apply, Matrix.smul_apply] at h01

/-- A purely imaginary rectangular coefficient is allowed by the complex
Sylvester proof; B need not be self-adjoint. -/
example :
    let B : ℂ →L[ℂ] ℂ := Complex.I • ContinuousLinearMap.id ℂ ℂ
    let A : ℂ →L[ℂ] ℂ := (5:ℂ) • ContinuousLinearMap.id ℂ ℂ
    let T : ℂ →L[ℂ] ℂ := (2:ℂ) • ContinuousLinearMap.id ℂ ℂ
    ‖B‖ ≤ ‖A.comp B - B.comp T‖ / 3 := by
  dsimp only
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_le_residual_div
    ((5:ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (Complex.I • ContinuousLinearMap.id ℂ ℂ)
    ((2:ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (by norm_num : (2:ℝ)<5)
    (by intro y; simp [Complex.sq_norm, Complex.normSq_apply]; ring_nf; exact le_rfl)
    (by intro z; simp [Complex.sq_norm, Complex.normSq_apply]; ring_nf; exact le_rfl)
  norm_num at h ⊢
  exact h

/-- Whole-source Plain CKG consumption at the physical scale f. The residual
certificate is for K/f, so its actual-parent bound is multiplied by f here. -/
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian)
    (U : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)))
    (hU : ∀ z, ‖U z‖=‖z‖)
    {f : ℝ} (hf : 0<f)
    (hsep : ∀ i,
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i →
      4*f < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i →
      (51/10)*f ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i)
    (hcenter : ∀ z, inner ℂ
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector (CFC.sqrt (hermGibbs H hH 1))) (U z)=0)
    (hcap : ∀ z, (inner ℂ z
      (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgPlainParentOp H hH 1
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))) U z)).re ≤ ((39/10)*f)*‖z‖^2)
    (hres : ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialResidual (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgPlainParentOp H hH 1
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))) U‖ ≤ f/250000) :
    ‖((ContinuousLinearMap.id ℂ (EuclideanSpace ℂ
        (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)))) -
      Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
        (physicalCkgPlainParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgPlainParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f))).comp (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U)‖
      ≤ (1:ℝ)/300000 := by
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_composed_trialProjection_eq _ U hU]
  have h := physicalCkgPlain_low_trial_norm_le (by norm_num : 0<2) H hH
    (by norm_num : (0:ℝ)<1) U
    (show 4*f < (51/10)*f by nlinarith)
    (show (39/10)*f < (51/10)*f by nlinarith)
    hsep hcenter hcap hres
  have hc : (f/250000) / ((51/10)*f-(39/10)*f) = (1:ℝ)/300000 := by
    field_simp
    ring
  simpa only [hc] using h

/-- Whole-source Damped CKG consumption at the physical scale f. The residual
certificate is for K/f, so its actual-parent bound is multiplied by f here. -/
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian)
    (U : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ
      (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)))
    (hU : ∀ z, ‖U z‖=‖z‖)
    {f : ℝ} (hf : 0<f)
    (hsep : ∀ i,
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i →
      4*f < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i →
      (51/10)*f ≤ Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) i)
    (hcenter : ∀ z, inner ℂ
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEuclideanVector (CFC.sqrt (hermGibbs H hH 1))) (U z)=0)
    (hcap : ∀ z, (inner ℂ z
      (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgDampedParentOp H hH 1
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))) U z)).re ≤ ((39/10)*f)*‖z‖^2)
    (hres : ‖Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialResidual (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (physicalCkgDampedParentOp H hH 1
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))) U‖ ≤ f/1000000) :
    ‖((ContinuousLinearMap.id ℂ (EuclideanSpace ℂ
        (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)))) -
      Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.sourceMap (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection
        (physicalCkgDampedParentOp H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
        (physicalCkgDampedParentOp_selfAdjoint H hH 1 (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)) (4*f))).comp (Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.trialProjection U)‖
      ≤ (1:ℝ)/1200000 := by
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_composed_trialProjection_eq _ U hU]
  have h := physicalCkgDamped_low_trial_norm_le (by norm_num : 0<2) H hH
    (by norm_num : (0:ℝ)<1) U
    (show 4*f < (51/10)*f by nlinarith)
    (show (39/10)*f < (51/10)*f by nlinarith)
    hsep hcenter hcap hres
  have hc : (f/1000000) / ((51/10)*f-(39/10)*f) = (1:ℝ)/1200000 := by
    field_simp
    ring
  simpa only [hc] using h

#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.exists_norming_singular_vector
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_le_residual_div_of_range_coercive
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.norm_composed_trialProjection_eq
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.projected_block_norm_le
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.source_high_trial_norm_le
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.highProjection_eq_sub_low_of_centered
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.source_low_trial_norm_le
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport.source_low_trialProjection_norm_le
#print axioms ResidualTransport.physicalCkgPlain_low_trial_norm_le
#print axioms ResidualTransport.physicalCkgDamped_low_trial_norm_le

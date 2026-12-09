import QuantumAlgorithmResearch.GibbsParentHamiltonian.CompressedObservableTransport
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.BlockSpectralCertification
import Qatlib.Concepts.GibbsSource.SpectralGeom.CompressedObservableTransport
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.RankSensitiveTraceTransport
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-! Exact matrix consumers, multiplicities, and necessary conditions for
sharp compressed observable spectral transport. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests

private def leftMode : Operator 2 := matUnit 0 1 1
private def rightMode : Operator 2 := matUnit 1 0 1
private noncomputable def firstVector : Operator 2 :=
  (3/5:ℂ) • leftMode+(4/5:ℂ) • rightMode
private noncomputable def secondVector : Operator 2 :=
  (3/5:ℂ) • leftMode-(4/5:ℂ) • rightMode
private noncomputable def firstProjection : Operator 2 →ₗ[ℂ] Operator 2 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne firstVector
private noncomputable def secondProjection : Operator 2 →ₗ[ℂ] Operator 2 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne secondVector
private noncomputable def sharpEffect : Operator 2 →ₗ[ℂ] Operator 2 :=
  (1/2:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne (leftMode+rightMode)

private theorem firstVector_inner : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner firstVector firstVector=1 := by
  norm_num [firstVector, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
private theorem secondVector_inner : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner secondVector secondVector=1 := by
  norm_num [secondVector, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
private theorem firstProjection_idempotent (X : Operator 2) :
    firstProjection (firstProjection X)=firstProjection X := by
  change Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner firstVector (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner firstVector X • firstVector) • firstVector =
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner firstVector X • firstVector
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, firstVector_inner, mul_one]
private theorem secondProjection_idempotent (X : Operator 2) :
    secondProjection (secondProjection X)=secondProjection X := by
  change Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner secondVector (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner secondVector X • secondVector) • secondVector =
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner secondVector X • secondVector
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, secondVector_inner, mul_one]
private theorem sharpEffect_selfAdjoint : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint sharpEffect := by
  intro X Y
  change Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner ((1/2:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne (leftMode+rightMode) X) Y=
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X ((1/2:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne (leftMode+rightMode) Y)
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint]
  norm_num

private theorem fixture_ranks :
    Module.finrank ℂ (LinearMap.range firstProjection)=1 ∧
    Module.finrank ℂ (LinearMap.range secondProjection)=1 := by
  have hp := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_eq_finrank_range firstProjection firstProjection_idempotent
  have hr := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_eq_finrank_range secondProjection secondProjection_idempotent
  rw [firstProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_rankOne, firstVector_inner, Complex.one_re] at hp
  rw [secondProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_rankOne, secondVector_inner, Complex.one_re] at hr
  exact ⟨by exact_mod_cast hp.symm, by exact_mod_cast hr.symm⟩

private theorem fixture_norm_identity (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (firstProjection X-secondProjection X)
      (firstProjection X-secondProjection X)).re=
      (24/25:ℝ)^2*(Complex.normSq (X 0 1)+Complex.normSq (X 1 0)) := by
  simp [firstProjection, secondProjection, firstVector, secondVector,
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

private theorem fixture_norm_bound (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (firstProjection X-secondProjection X)
      (firstProjection X-secondProjection X)).re≤
      (24/25:ℝ)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  rw [fixture_norm_identity]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, Fin.sum_univ_two]
  have h0 := Complex.normSq_nonneg (X 0 0)
  have h1 := Complex.normSq_nonneg (X 1 1)
  linarith

private theorem sharpEffect_form (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (sharpEffect X)).re=(1/2:ℝ)*Complex.normSq (X 0 1+X 1 0) := by
  simp [sharpEffect, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,
    matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem sharpEffect_lower (X : Operator 2) :
    0*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (sharpEffect X)).re := by
  rw [zero_mul, sharpEffect_form]
  exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)

private theorem sharpEffect_upper (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (sharpEffect X)).re≤1*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  rw [sharpEffect_form, one_mul]
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, Fin.sum_univ_two, Complex.normSq_apply,
    Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg ((X 0 1).re-(X 1 0).re),
    sq_nonneg ((X 0 1).im-(X 1 0).im),
    sq_nonneg (X 0 0).re, sq_nonneg (X 0 0).im,
    sq_nonneg (X 1 1).re, sq_nonneg (X 1 1).im]

private theorem first_constant (X : Operator 2) (hX : firstProjection X=X) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (sharpEffect X)).re=(49/50:ℝ)*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  rw [← hX]
  simp [firstProjection, firstVector, sharpEffect, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im]
  ring

private theorem second_constant (X : Operator 2) (hX : secondProjection X=X) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (sharpEffect X)).re=(1/50:ℝ)*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  rw [← hX]
  simp [secondProjection, secondVector, sharpEffect, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im]
  ring

private theorem first_ordered_value :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression firstProjection sharpEffect 3)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint firstProjection sharpEffect
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint firstVector) sharpEffect_selfAdjoint 3) 0=49/50 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_ordered_eq_of_constant_range
    firstProjection sharpEffect (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint firstVector)
    sharpEffect_selfAdjoint firstProjection_idempotent (by norm_num) first_constant
  simp [fixture_ranks.1]

private theorem second_ordered_value :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression secondProjection sharpEffect 3)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint secondProjection sharpEffect
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint secondVector) sharpEffect_selfAdjoint 3) 0=1/50 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_ordered_eq_of_constant_range
    secondProjection sharpEffect (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint secondVector)
    sharpEffect_selfAdjoint secondProjection_idempotent (by norm_num) second_constant
  simp [fixture_ranks.2]

/-- The genuine lowest eigenvalues of two rank-one compressions attain the
sharp sine-angle constant, at 49/50 and 1/50. -/
theorem gcot_sharp_ordered_values :
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression firstProjection sharpEffect 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint firstProjection sharpEffect
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint firstVector) sharpEffect_selfAdjoint 3) 0-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression secondProjection sharpEffect 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint secondProjection sharpEffect
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint secondVector) sharpEffect_selfAdjoint 3) 0|=24/25 := by
  rw [first_ordered_value, second_ordered_value]
  norm_num

/-- The sharp finite matrix fixture consumes the actual ordered theorem. -/
theorem gcot_sharp_ordered_consumer :
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression firstProjection sharpEffect 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint firstProjection sharpEffect
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint firstVector) sharpEffect_selfAdjoint 3) 0-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression secondProjection sharpEffect 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint secondProjection sharpEffect
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint secondVector) sharpEffect_selfAdjoint 3) 0|≤24/25 := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_compressedObservable_ordered_transport
    firstProjection secondProjection sharpEffect
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint firstVector) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint secondVector)
    sharpEffect_selfAdjoint firstProjection_idempotent secondProjection_idempotent
    (fixture_ranks.1.trans fixture_ranks.2.symm)
    (ε:=24/25) (a:=0) (b:=1) (κ:=3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) fixture_norm_bound sharpEffect_lower sharpEffect_upper 0
    (by rw [fixture_ranks.1]; norm_num)
  norm_num only [sub_zero, one_mul] at h
  exact h

/-- The actual sharp fixture also consumes the full lower partial sum theorem. -/
theorem gcot_sharp_lower_sum_consumer :
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLowerEigenvalueSum (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression firstProjection sharpEffect 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint firstProjection sharpEffect
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint firstVector) sharpEffect_selfAdjoint 3) 1-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLowerEigenvalueSum (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression secondProjection sharpEffect 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint secondProjection sharpEffect
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint secondVector) sharpEffect_selfAdjoint 3) 1|≤24/25 := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_compressedObservable_lowerSum_transport
    firstProjection secondProjection sharpEffect
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint firstVector) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint secondVector)
    sharpEffect_selfAdjoint firstProjection_idempotent secondProjection_idempotent
    (fixture_ranks.1.trans fixture_ranks.2.symm)
    (ε:=24/25) (a:=0) (b:=1) (κ:=3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) fixture_norm_bound sharpEffect_lower sharpEffect_upper 1
    (by rw [fixture_ranks.1])
  norm_num only [Nat.cast_one, sub_zero, one_mul] at h
  exact h

private noncomputable def pairProjection : Operator 2 →ₗ[ℂ] Operator 2 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne leftMode+Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne rightMode
private theorem pairProjection_apply (X : Operator 2) :
    pairProjection X=X 0 1 • leftMode+X 1 0 • rightMode := by
  simp [pairProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left]
private theorem pairProjection_selfAdjoint : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint pairProjection := by
  intro X Y
  simp only [pairProjection, LinearMap.add_apply, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.conjTranspose_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  exact congrArg₂ (·+·) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint leftMode X Y)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint rightMode X Y)
private theorem pairProjection_idempotent (X : Operator 2) :
    pairProjection (pairProjection X)=pairProjection X := by
  simp [pairProjection_apply, leftMode, rightMode, matUnit_apply]
private theorem pairProjection_rank :
    Module.finrank ℂ (LinearMap.range pairProjection)=2 := by
  have ht := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_eq_finrank_range pairProjection pairProjection_idempotent
  have he : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace pairProjection=2 := by
    norm_num [pairProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace,
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, Fintype.sum_prod_type]
  rw [he] at ht
  exact_mod_cast ht.symm

private theorem zero_selfAdjoint : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (0 : Operator 2 →ₗ[ℂ] Operator 2) := by
  intro X Y
  simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]

/-- A rank-two zero compression has two genuine zero eigenvalues. The closed
count includes both, and the complementary lift contributes none. -/
theorem gcot_degenerate_zero_count :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompressedCount pairProjection 0 pairProjection_selfAdjoint zero_selfAdjoint 1 0=2 := by
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompressedCount_eq_rank pairProjection 0 pairProjection_selfAdjoint
    zero_selfAdjoint pairProjection_idempotent (by norm_num : (0:ℝ)<1)
    (fun X => by simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]), pairProjection_rank]

theorem gcot_degenerate_zero_ordered (k : Fin (Fintype.card (Fin 2 × Fin 2))) (hk : k.val<2) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression pairProjection 0 1)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint pairProjection 0
        pairProjection_selfAdjoint zero_selfAdjoint 1) k=0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_ordered_eq_of_constant_range
    pairProjection 0 pairProjection_selfAdjoint zero_selfAdjoint pairProjection_idempotent
    (by norm_num) (fun X _ => by simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner])
  simpa only [pairProjection_rank] using hk

/-- At angle one, the projected vector can vanish, so normalization and
the projection-induced subspace injection require a strict angle. -/
theorem gcot_angle_one_projection_zero :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne rightMode leftMode=0 ∧
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (leftMode-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne rightMode leftMode)
      (leftMode-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne rightMode leftMode)).re=
      (1:ℝ)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner leftMode leftMode).re := by
  norm_num [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- Omitting complementary separation counts the entire ambient zero space
although the actual compressed range has rank zero. -/
theorem gcot_unseparated_complement_rejected :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompressedCount (0 : Operator 2 →ₗ[ℂ] Operator 2) 0
      zero_selfAdjoint zero_selfAdjoint 0 0=4 ∧
    Module.finrank ℂ (LinearMap.range (0 : Operator 2 →ₗ[ℂ] Operator 2))=0 := by
  have hL : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression (0 : Operator 2 →ₗ[ℂ] Operator 2) 0 0=0 := by
    ext X i j
    simp [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression]
  have hspec (i : Fin 2 × Fin 2) :
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression (0 : Operator 2 →ₗ[ℂ] Operator 2) 0 0)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint 0 0 zero_selfAdjoint zero_selfAdjoint 0) i=0 := by
    have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_eigenvalues_abs_le_of_norm_bound
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression (0 : Operator 2 →ₗ[ℂ] Operator 2) 0 0)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint 0 0 zero_selfAdjoint zero_selfAdjoint 0)
      (ε:=0) le_rfl (fun X => by rw [hL]; simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]) i
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  constructor
  · simp [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompressedCount, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceAtMostModes, hspec]
  · simp

/-- Bounded real quadratic forms alone do not supply a self-adjoint spectrum. -/
theorem gcot_selfAdjoint_required :
    (∀ X : Operator 2, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (((Complex.I:ℂ) •
      (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2)) X)).re=0) ∧
    ¬ Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint ((Complex.I:ℂ) • (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2)) := by
  constructor
  · intro X
    change (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Complex.I • X)).re=0
    rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re]
    ring
  · intro h
    have hf := h leftMode leftMode
    norm_num [leftMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two] at hf
    have him := congrArg Complex.im hf
    norm_num at him


private def upperMode : Operator 2 := matUnit 1 1 1
private noncomputable def actualParent : Operator 2 →ₗ[ℂ] Operator 2 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne leftMode+(2:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne rightMode+(10:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne upperMode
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
  rw [hW leftMode, hW rightMode, hW upperMode]

private noncomputable def nonorthogonalCoordinates : (Fin 2 → ℂ) →ₗ[ℂ] Operator 2 where
  toFun v := v 0 • leftMode+(v 0+2*v 1) • rightMode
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
    nonorthogonalCoordinates v=v 0 • leftMode+(v 0+2*v 1) • rightMode := rfl
private theorem nonorthogonalCoordinates_injective :
    Function.Injective nonorthogonalCoordinates := by
  intro u v h
  have h0 := congrArg (fun X : Operator 2 => X 0 1) h
  have h1 := congrArg (fun X : Operator 2 => X 1 0) h
  simp [nonorthogonalCoordinates_apply, leftMode, rightMode, matUnit_apply] at h0 h1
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
      leftMode, rightMode, matUnit_apply]
  · rintro X ⟨Y, rfl⟩
    refine ⟨![Y 0 1, (Y 1 0-Y 0 1)/2], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonorthogonalCoordinates_apply, pairProjection_apply,
        leftMode, rightMode, matUnit_apply]
    ring

/-- The regression uses the actual nonorthogonal Gram on all complex inputs. -/
theorem gcot_nonorthogonal_Gram (v : Fin 2 → ℂ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (nonorthogonalCoordinates v) (nonorthogonalCoordinates v)).re=
      Complex.normSq (v 0)+Complex.normSq (v 0+2*v 1) := by
  simp [nonorthogonalCoordinates_apply, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,
    matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem gcot_nonorthogonal_complex_coordinate :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (nonorthogonalCoordinates ![1,0]) (nonorthogonalCoordinates ![0,1])=2 ∧
      nonorthogonalCoordinates ![Complex.I,0]=Complex.I • (leftMode+rightMode) := by
  constructor
  · norm_num [nonorthogonalCoordinates_apply, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,
      matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [nonorthogonalCoordinates_apply, smul_add]

private theorem actualParent_energy (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (actualParent X)).re=
      Complex.normSq (X 0 1)+2*Complex.normSq (X 1 0)+10*Complex.normSq (X 1 1) := by
  simp [actualParent, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, upperMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,
    matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem actualParent_nonneg (X : Operator 2) :
    0≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (actualParent X)).re := by
  rw [actualParent_energy]
  nlinarith [Complex.normSq_nonneg (X 0 1), Complex.normSq_nonneg (X 1 0),
    Complex.normSq_nonneg (X 1 1)]

private theorem actualParent_kernel (X : Operator 2) (hX : actualParent X=0) :
    ∃ a : ℂ, X=a • matUnit 0 0 1 := by
  have h01 := congrArg (fun Y : Operator 2 => Y 0 1) hX
  have h10 := congrArg (fun Y : Operator 2 => Y 1 0) hX
  have h11 := congrArg (fun Y : Operator 2 => Y 1 1) hX
  simp [actualParent, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, upperMode,
    Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply] at h01 h10 h11
  refine ⟨X 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matUnit_apply, h01, h10, h11]

private noncomputable def actualLowModes : Finset (Fin 2 × Fin 2) :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes actualParent actualParent_selfAdjoint 3

/-- The concrete source parent has exactly two positive eigenmodes below three.
Their multiplicity is certified from the actual trial and complementary blocks. -/
theorem gcot_actual_low_count : actualLowModes.card=2 := by
  have hcount := Qatlib.Concepts.GibbsSource.SpectralGeom.source_lowSpectral_count_of_blocks actualParent pairProjection
    actualParent_selfAdjoint pairProjection_selfAdjoint pairProjection_idempotent
    (matUnit 0 0 1)
    (by simp [actualParent, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, upperMode,
      Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply])
    (by simp [pairProjection_apply, matUnit_apply])
    actualParent_nonneg
    actualParent_kernel (lam:=2) (μ:=10) (t:=3) (by norm_num) (by norm_num)
    (fun X => by
      rw [actualParent_energy]
      simp [pairProjection_apply, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply,
        Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply,
        Complex.mul_re]
      nlinarith [sq_nonneg (X 0 1).re, sq_nonneg (X 0 1).im])
    (fun X hPX hGX => by
      have h01 := congrArg (fun Y : Operator 2 => Y 0 1) hPX
      have h10 := congrArg (fun Y : Operator 2 => Y 1 0) hPX
      simp [pairProjection_apply, leftMode, rightMode, matUnit_apply] at h01 h10
      have h00 : X 0 0=0 := by simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, star_one, one_mul] using hGX
      rw [actualParent_energy]
      simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, Fin.sum_univ_two, h01, h10, h00])
  simpa only [actualLowModes, pairProjection_rank] using! hcount

private theorem actualLowModes_separation
    (i : Fin 2 × Fin 2) (hi : i∉actualLowModes)
    (hne : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues actualParent actualParent_selfAdjoint i≠0) :
    (1:ℝ)^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues actualParent actualParent_selfAdjoint i-3/2)^2 := by
  have hnonneg := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues_nonneg actualParent actualParent_selfAdjoint
    actualParent_nonneg i
  have hpos : 0<Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues actualParent actualParent_selfAdjoint i :=
    lt_of_le_of_ne hnonneg hne.symm
  have hgt : 3<Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues actualParent actualParent_selfAdjoint i := by
    by_contra h
    apply hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, le_of_not_gt h⟩
  nlinarith

private theorem actualResidual (v : Fin 2 → ℂ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)
      (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)).re=
      (1/2:ℝ)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (nonorthogonalCoordinates v) (nonorthogonalCoordinates v)).re := by
  rw [gcot_nonorthogonal_Gram]
  simp [actualParent, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, nonorthogonalCoordinates_apply, leftMode, rightMode,
    upperMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- A concrete four-dimensional parent, an actual spectral set, and genuine
nonorthogonal complex coordinates feed every ordered observable consumer. -/
theorem gcot_nonorthogonal_actual_certificate :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceCompressedObservableTransport pairProjection
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut actualParent actualParent_selfAdjoint actualLowModes)
      pairProjection_selfAdjoint
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_selfAdjoint actualParent actualParent_selfAdjoint actualLowModes)
      2 (1/2) := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_compressedObservable_certificate actualParent pairProjection
    actualParent_selfAdjoint pairProjection_selfAdjoint pairProjection_idempotent
    (matUnit 0 0 1) (by simp [pairProjection_apply, matUnit_apply]) actualParent_kernel
    nonorthogonalCoordinates nonorthogonalCoordinates_injective nonorthogonalCoordinates_range
    actualLowModes gcot_actual_low_count (c:=3/2) (ρ:=1/2) (d:=1)
    (by norm_num) (by norm_num) (by norm_num) actualLowModes_separation
    (fun v => by simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using (actualResidual v).le)
  simpa only [div_one] using h

/-- Dropping the actual coordinate Gram makes the same concrete residual
certificate false, already at the first coordinate vector. -/
theorem gcot_identity_Gram_rejected :
    ¬ (∀ v : Fin 2 → ℂ,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)
        (actualParent (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)).re≤
      (1/2:ℝ)^2*(Complex.normSq (v 0)+Complex.normSq (v 1))) := by
  intro h
  have hf := h ![1,0]
  rw [actualResidual, gcot_nonorthogonal_Gram] at hf
  norm_num at hf


private theorem lowerSum_one
    (L : Operator 2 →ₗ[ℂ] Operator 2) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLowerEigenvalueSum L hL 1=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue L hL 0 := by
  classical
  have hset : (Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin 2 × Fin 2)) => i.val<1))={0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      apply Fin.ext
      simpa using (show i.val=0 by omega)
    · intro hi
      subst i
      norm_num
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLowerEigenvalueSum, hset, Finset.sum_singleton]

/-- The first lower partial sum attains the same sharp constant. -/
theorem gcot_sharp_lower_sum_value :
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLowerEigenvalueSum (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression firstProjection sharpEffect 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint firstProjection sharpEffect
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint firstVector) sharpEffect_selfAdjoint 3) 1-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLowerEigenvalueSum (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression secondProjection sharpEffect 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint secondProjection sharpEffect
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint secondVector) sharpEffect_selfAdjoint 3) 1|=24/25 := by
  rw [lowerSum_one, lowerSum_one]
  exact gcot_sharp_ordered_values

/-- An underestimated angle coefficient fails on the actual ordered spectra. -/
theorem gcot_smaller_ordered_budget_rejected :
    ¬ |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression firstProjection sharpEffect 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint firstProjection sharpEffect
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint firstVector) sharpEffect_selfAdjoint 3) 0-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression secondProjection sharpEffect 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint secondProjection sharpEffect
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint secondVector) sharpEffect_selfAdjoint 3) 0|≤12/25 := by
  rw [gcot_sharp_ordered_values]
  norm_num

/-- The empty trial range is accepted by the complete compression certificate. -/
theorem gcot_zero_rank :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceCompressedObservableTransport (0 : Operator 2 →ₗ[ℂ] Operator 2) 0
      zero_selfAdjoint zero_selfAdjoint 0 0 := by
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.source_compressedObservable_transport
    (0 : Operator 2 →ₗ[ℂ] Operator 2) 0 zero_selfAdjoint zero_selfAdjoint
    (fun _ => rfl) (fun _ => rfl) (by simp) (by simp) le_rfl (by norm_num)
  intro X
  simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]

/-- A literal consumer retains every input of the sharp ordered theorem. -/
theorem gcot_ordered_literal
    {D : ℕ} (P R A : Operator D →ₗ[ℂ] Operator D)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hR : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint R) (hA : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint A)
    (hPP : ∀ X, P (P X)=P X) (hRR : ∀ X, R (R X)=R X)
    (hdim : Module.finrank ℂ (LinearMap.range P)=Module.finrank ℂ (LinearMap.range R))
    {ε a b κ : ℝ} (hε : 0≤ε) (hε1 : ε<1) (hab : a≤b)
    (hκ : b+(b-a)*ε<κ)
    (hclose : ∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P X-R X) (P X-R X)).re≤ε^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re)
    (hlower : ∀ X, a*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re)
    (hupper : ∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re≤b*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re)
    (k : Fin (Fintype.card (Fin D × Fin D)))
    (hk : k.val<Module.finrank ℂ (LinearMap.range P)) :
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression P A κ)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint P A hP hA κ) k-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression R A κ)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint R A hR hA κ) k|≤(b-a)*ε :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.source_compressedObservable_ordered_transport P R A hP hR hA hPP hRR hdim
    hε hε1 hab hκ hclose hlower hupper k hk

/-- A literal count consumer retains both projection and observable inputs. -/
theorem gcot_count_literal
    {D : ℕ} (P R A : Operator D →ₗ[ℂ] Operator D)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hR : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint R) (hA : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint A)
    (hPP : ∀ X, P (P X)=P X) (hRR : ∀ X, R (R X)=R X)
    {ε a b κ t : ℝ} (hε : 0≤ε) (hε1 : ε<1) (hab : a≤b)
    (ht : t+(b-a)*ε<κ)
    (hclose : ∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P X-R X) (P X-R X)).re≤ε^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re)
    (hlower : ∀ X, a*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re)
    (hupper : ∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re≤b*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompressedCount P A hP hA κ t≤
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompressedCount R A hR hA κ (t+(b-a)*ε) :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.source_compressedObservable_count_transport P R A hP hR hA hPP hRR
    hε hε1 hab ht hclose hlower hupper

/-- The original complete plain CKG source certifies the actual ordered
energy-band compression from the same arbitrary complex trial coordinates. -/
theorem gcot_plain_physical_energyBand_ordered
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
      ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re)
    (B : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))
    (k : Fin (Fintype.card (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))))
    (hk : k.val<r) :
    let L := physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hL := physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let R := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S
    let hR := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_selfAdjoint L hL S
    let Q := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)
    let hQ := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH B)
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression P Q 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint P Q hP hQ 3) k-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression R Q 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint R Q hR hQ 3) k|≤ρ/d := by
  let Q := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)
  have hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH B)
  have hQQ : ∀ X, Q (Q X)=Q X :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH B)
  have hform (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Q X)).re=(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q X) (Q X)).re := by
    simpa only [hQQ] using congrArg Complex.re (hQ X (Q X)).symm
  have hcert := physicalLocalPauliCkgPlain_centeredResidual_compressedObservable
    hn H hH hβ P hP hPP hPG F hF hspan S hcount hρ hd hsmall hsep hres
  have hκ : 1+(1-0)*(ρ/d)<(3:ℝ) := by
    have he : ρ/d<1 := (div_lt_one hd).mpr hsmall
    linarith
  have h := hcert Q hQ 0 1 3 (by norm_num) hκ
    (fun X => by rw [zero_mul, hform]; exact Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg _)
    (fun X => by rw [one_mul, hform]; exact Qatlib.Concepts.GibbsSource.SpectralGeom.source_projection_norm_le Q hQ hQQ X)
  simpa only [sub_zero, one_mul] using h.2.1 k hk

/-- The original complete damped CKG source certifies the actual ordered
energy-band compression from the same arbitrary complex trial coordinates. -/
theorem gcot_damped_physical_energyBand_ordered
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
      ρ^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re)
    (B : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))
    (k : Fin (Fintype.card (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))))
    (hk : k.val<r) :
    let L := physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let hL := physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    let R := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S
    let hR := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_selfAdjoint L hL S
    let Q := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)
    let hQ := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH B)
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression P Q 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint P Q hP hQ 3) k-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression R Q 3)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint R Q hR hQ 3) k|≤ρ/d := by
  let Q := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)
  have hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_selfAdjoint _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_isHermitian H hH B)
  have hQQ : ∀ X, Q (Q X)=Q X :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression_idempotent _ (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand_idempotent H hH B)
  have hform (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Q X)).re=(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Q X) (Q X)).re := by
    simpa only [hQQ] using congrArg Complex.re (hQ X (Q X)).symm
  have hcert := physicalLocalPauliCkgDamped_centeredResidual_compressedObservable
    hn H hH hβ P hP hPP hPG F hF hspan S hcount hρ hd hsmall hsep hres
  have hκ : 1+(1-0)*(ρ/d)<(3:ℝ) := by
    have he : ρ/d<1 := (div_lt_one hd).mpr hsmall
    linarith
  have h := hcert Q hQ 0 1 3 (by norm_num) hκ
    (fun X => by rw [zero_mul, hform]; exact Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg _)
    (fun X => by rw [one_mul, hform]; exact Qatlib.Concepts.GibbsSource.SpectralGeom.source_projection_norm_le Q hQ hQQ X)
  simpa only [sub_zero, one_mul] using h.2.1 k hk


#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_projection_rayleigh_transport
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_eigenvector_fixed
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourceAtMostModes_kernel_energy_gt
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_compressedObservable_count_transport
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompressedCount_eq_rank_of_range_cap
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue_le_iff
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_compressedObservable_ordered_transport
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_compressedObservable_lowerSum_transport
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_compressedObservable_certificate
#print axioms physicalLocalPauliCkgPlain_centeredResidual_compressedObservable
#print axioms physicalLocalPauliCkgDamped_centeredResidual_compressedObservable
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_ordered_eq_of_constant_range
#print axioms gcot_sharp_ordered_values
#print axioms gcot_sharp_ordered_consumer
#print axioms gcot_sharp_lower_sum_consumer
#print axioms gcot_degenerate_zero_count
#print axioms gcot_degenerate_zero_ordered
#print axioms gcot_angle_one_projection_zero
#print axioms gcot_unseparated_complement_rejected
#print axioms gcot_selfAdjoint_required
#print axioms gcot_nonorthogonal_Gram
#print axioms gcot_nonorthogonal_complex_coordinate
#print axioms gcot_actual_low_count
#print axioms gcot_nonorthogonal_actual_certificate
#print axioms gcot_identity_Gram_rejected
#print axioms gcot_sharp_lower_sum_value
#print axioms gcot_smaller_ordered_budget_rejected
#print axioms gcot_zero_rank
#print axioms gcot_ordered_literal
#print axioms gcot_count_literal
#print axioms gcot_plain_physical_energyBand_ordered
#print axioms gcot_damped_physical_energyBand_ordered

end QuantumAlgorithmResearchTests

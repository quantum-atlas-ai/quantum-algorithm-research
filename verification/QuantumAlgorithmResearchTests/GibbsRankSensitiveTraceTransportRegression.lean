import QuantumAlgorithmResearch.GibbsParentHamiltonian.RankSensitiveTraceTransport
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.BlockSpectralCertification
import Qatlib.Concepts.GibbsSource.SpectralGeom.EnergyBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.RankSensitiveTraceTransport


/-! Literal consumers and exact sharp fixtures for rank-sensitive observable transport. -/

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

/-- The actual two projections have equal rank one. -/
theorem grtt_fixture_ranks :
    Module.finrank ℂ (LinearMap.range firstProjection)=1 ∧
      Module.finrank ℂ (LinearMap.range secondProjection)=1 := by
  have hp := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_eq_finrank_range firstProjection firstProjection_idempotent
  have hr := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_eq_finrank_range secondProjection secondProjection_idempotent
  rw [firstProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_rankOne, firstVector_inner, Complex.one_re] at hp
  rw [secondProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_rankOne, secondVector_inner, Complex.one_re] at hr
  exact ⟨by exact_mod_cast hp.symm, by exact_mod_cast hr.symm⟩

/-- This exact complex-operator norm identity determines the full projector distance. -/
theorem grtt_fixture_norm_identity (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (firstProjection X-secondProjection X)
      (firstProjection X-secondProjection X)).re =
        (24/25:ℝ)^2*(Complex.normSq (X 0 1)+Complex.normSq (X 1 0)) := by
  simp [firstProjection, secondProjection, firstVector, secondVector,
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

theorem grtt_fixture_norm_bound (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (firstProjection X-secondProjection X)
      (firstProjection X-secondProjection X)).re ≤
        (24/25:ℝ)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  rw [grtt_fixture_norm_identity]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, Fin.sum_univ_two]
  have h0 := Complex.normSq_nonneg (X 0 0)
  have h1 := Complex.normSq_nonneg (X 1 1)
  linarith

/-- A rank-one effect attains the complete trace-transport constant. -/
theorem grtt_sharp_effect_trace :
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (sharpEffect.comp firstProjection)-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (sharpEffect.comp secondProjection)|=24/25 := by
  rw [firstProjection, secondProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_comp_rankOne,
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_comp_rankOne]
  norm_num [sharpEffect, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, firstVector, secondVector,
    leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- The same fixture attains the rank-sensitive bound through the actual theorem. -/
theorem grtt_sharp_effect_consumer :
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (sharpEffect.comp firstProjection)-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (sharpEffect.comp secondProjection)|≤24/25 := by
  have he (X : Operator 2) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (sharpEffect X)).re=
        (1/2:ℝ)*Complex.normSq (X 0 1+X 1 0) := by
    simp [sharpEffect, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,
      matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hcap (X : Operator 2) :
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (sharpEffect X)).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
    rw [he]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, Fin.sum_univ_two, Complex.normSq_apply,
      Complex.add_re, Complex.add_im]
    nlinarith [sq_nonneg ((X 0 1).re-(X 1 0).re),
      sq_nonneg ((X 0 1).im-(X 1 0).im),
      sq_nonneg (X 0 0).re, sq_nonneg (X 0 0).im,
      sq_nonneg (X 1 1).re, sq_nonneg (X 1 1).im]
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_equalRank_effect_trace_bound
    firstProjection secondProjection sharpEffect
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint firstVector) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint secondVector)
    firstProjection_idempotent secondProjection_idempotent
    (grtt_fixture_ranks.1.trans grtt_fixture_ranks.2.symm)
    (ε:=24/25) (w:=1) (by norm_num) zero_le_one grtt_fixture_norm_bound
    (fun X => by rw [he]; exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
    (fun X => by simpa only [one_mul] using hcap X)
  simpa only [grtt_fixture_ranks.1, Nat.cast_one, one_mul, mul_one] using h

/-- Scalar shifts cancel while the actual observable width scales the sharp value. -/
theorem grtt_shifted_observable_sharp :
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (((7:ℂ) • LinearMap.id+(5:ℂ) • sharpEffect).comp firstProjection)-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (((7:ℂ) • LinearMap.id+(5:ℂ) • sharpEffect).comp secondProjection)|
      =24/5 := by
  rw [firstProjection, secondProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_comp_rankOne,
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_comp_rankOne]
  norm_num [sharpEffect, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, firstVector, secondVector,
    leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- The equal-rank hypothesis is essential to cancel the scalar part of an observable. -/
theorem grtt_unequal_rank_shift_rejected :
    ¬ |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2).comp firstProjection)-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2).comp
        (0 : Operator 2 →ₗ[ℂ] Operator 2))|≤0 := by
  simp only [LinearMap.id_comp, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_eq_finrank_range firstProjection
    firstProjection_idempotent, grtt_fixture_ranks.1]
  norm_num [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix, Matrix.trace]

private noncomputable def upperHalf : Operator 2 →ₗ[ℂ] Operator 2 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne (matUnit 0 0 1)+Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne (matUnit 0 1 1)
private noncomputable def lowerHalf : Operator 2 →ₗ[ℂ] Operator 2 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne (matUnit 1 0 1)+Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne (matUnit 1 1 1)

/-- Two orthogonal rank-two projections make a rank-free unit error budget false. -/
theorem grtt_rank_factor_rejected :
    ¬ |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (upperHalf.comp upperHalf)-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (upperHalf.comp lowerHalf)|≤1 := by
  norm_num [upperHalf, lowerHalf, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Fintype.sum_prod_type]

/-- A zero-width observable has exactly equal traces on equal-rank projections. -/
theorem grtt_zero_width
    {D : ℕ} (P R A : Operator D →ₗ[ℂ] Operator D)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hR : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint R)
    (hPP : ∀ X, P (P X)=P X) (hRR : ∀ X, R (R X)=R X)
    (hdim : Module.finrank ℂ (LinearMap.range P)=
      Module.finrank ℂ (LinearMap.range R))
    {ε a : ℝ} (hε : 0≤ε)
    (hclose : ∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P X-R X) (P X-R X)).re≤
      ε^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re)
    (hA : ∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re=a*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (A.comp P)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (A.comp R) := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_equalRank_observable_trace_bound P R A hP hR hPP hRR hdim
    hε (a:=a) (b:=a) le_rfl hclose
    (fun X => (hA X).ge) (fun X => (hA X).le)
  simp only [sub_self, zero_mul] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

/-- The literal real-form observable consumer retains its complete width and rank. -/
theorem grtt_observable_literal
    {D : ℕ} (P R A : Operator D →ₗ[ℂ] Operator D)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hR : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint R)
    (hPP : ∀ X, P (P X)=P X) (hRR : ∀ X, R (R X)=R X)
    (hdim : Module.finrank ℂ (LinearMap.range P)=
      Module.finrank ℂ (LinearMap.range R))
    {ε a b : ℝ} (hε : 0≤ε) (hab : a≤b)
    (hclose : ∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (P X-R X) (P X-R X)).re≤
      ε^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re)
    (hAlower : ∀ X, a*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re)
    (hAupper : ∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re≤b*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) :
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (A.comp P)-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (A.comp R)|≤
      (b-a)*ε*(Module.finrank ℂ (LinearMap.range P) : ℝ) :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.source_equalRank_observable_trace_bound P R A hP hR hPP hRR hdim
    hε hab hclose hAlower hAupper


private noncomputable def wideProjection : Operator 2 →ₗ[ℂ] Operator 2 :=
  LinearMap.id-(1/2:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne (leftMode-rightMode)

private theorem wideProjection_idempotent (X : Operator 2) :
    wideProjection (wideProjection X)=wideProjection X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wideProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,
      matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem wideProjection_selfAdjoint : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint wideProjection := by
  intro X Y
  change Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (X-(1/2:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne (leftMode-rightMode) X) Y=
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Y-(1/2:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne (leftMode-rightMode) Y)
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_sub_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right,
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint]
  norm_num

/-- The observation projection can have rank three while the transported
cluster has rank one and the trace error still attains the smaller budget. -/
theorem grtt_wide_projection_sharp :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace wideProjection=3 ∧
      |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (wideProjection.comp firstProjection)-
        Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (wideProjection.comp secondProjection)|=24/25 := by
  constructor
  · norm_num [wideProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne,
      leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, Fintype.sum_prod_type]
  · rw [firstProjection, secondProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_comp_rankOne,
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_comp_rankOne]
    norm_num [wideProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, firstVector, secondVector,
      leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two]

theorem grtt_wide_projection_consumer :
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (wideProjection.comp firstProjection)-
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (wideProjection.comp secondProjection)|≤24/25 := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.source_equalRank_projection_trace_bound
    firstProjection secondProjection wideProjection
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint firstVector) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint secondVector)
    wideProjection_selfAdjoint firstProjection_idempotent secondProjection_idempotent
    wideProjection_idempotent (grtt_fixture_ranks.1.trans grtt_fixture_ranks.2.symm)
    (ε:=24/25) (by norm_num) grtt_fixture_norm_bound
  norm_num [grtt_fixture_ranks.1, grtt_wide_projection_sharp.1] at h ⊢
  exact h

/-- The rank factor counterexample has actual idempotents and full distance one. -/
theorem grtt_rank_two_fixture (X : Operator 2) :
    upperHalf (upperHalf X)=upperHalf X ∧
      lowerHalf (lowerHalf X)=lowerHalf X ∧
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (upperHalf X-lowerHalf X) (upperHalf X-lowerHalf X)).re=
        (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperHalf, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerHalf, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply]
  · simp [upperHalf, lowerHalf, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re]

theorem grtt_rank_two_dimensions :
    Module.finrank ℂ (LinearMap.range upperHalf)=2 ∧
      Module.finrank ℂ (LinearMap.range lowerHalf)=2 := by
  have hp := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_eq_finrank_range upperHalf (fun X => (grtt_rank_two_fixture X).1)
  have hr := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_eq_finrank_range lowerHalf (fun X => (grtt_rank_two_fixture X).2.1)
  norm_num [upperHalf, lowerHalf, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Fintype.sum_prod_type] at hp hr
  exact ⟨by exact_mod_cast hp.symm, by exact_mod_cast hr.symm⟩

/-- The actual six-mode angle certificate gives a rank-six trace budget even
when the observation projection has larger rank. -/
theorem grtt_sixMode_budget {D : ℕ}
    (L P Q : Operator D →ₗ[ℂ] Operator D) (hL : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint L)
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hQ : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint Q)
    (hPP : ∀ X, P (P X)=P X) (hQQ : ∀ X, Q (Q X)=Q X)
    (G : Operator D) (hPG : P G=0)
    (hker : ∀ Z, L Z=0 → ∃ a : ℂ, Z=a • G)
    (F : (Fin 6 → ℂ) →ₗ[ℂ] Operator D) (hF : Function.Injective F)
    (hspan : LinearMap.range F=LinearMap.range P)
    (S : Finset (Fin D × Fin D)) (hcount : S.card=6)
    {c s : ℝ} (hs : 0<s) (hlarge : 6≤Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace Q)
    (hsep : ∀ i, i∉S → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠0 →
      (s/20)^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i-c)^2)
    (hres : ∀ v, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (F v)-(c:ℂ) • F v)
      (L (F v)-(c:ℂ) • F v)).re≤(s/1000000)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) :
    |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (Q.comp P)-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (Q.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut L hL S))|≤
      (3/25000:ℝ) := by
  have h := (Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_observable_trace_certificate
    L P hL hP hPP G hPG hker F hF hspan S hcount
    (ρ:=s/1000000) (d:=s/20) (by positivity) (by positivity)
    (by linarith) hsep hres).2 Q hQ hQQ
  have hratio : (s/1000000)/(s/20)=(1/50000:ℝ) := by
    field_simp
    ring
  rw [hratio] at h
  norm_num only [Nat.cast_ofNat, min_eq_left hlarge] at h
  norm_num at h ⊢
  exact h

/-- Literal complete physical plain rank-sensitive observable and band consumer. -/
theorem grtt_physicalPlain_literal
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
    (∀ (A : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
      (a b : ℝ), a≤b →
      (∀ X, a*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re) →
      (∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re≤b*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) →
      |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (A.comp P)-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (A.comp
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
          (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) S))|≤
        (b-a)*(ρ/d)*(r:ℝ)) ∧
    ∀ B : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)),
      |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp P)-
        Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
            (physicalCkgPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) S))|≤
        (ρ/d)*min (r:ℝ) ((B.card:ℝ)^2) := by
  exact physicalLocalPauliCkgPlain_centeredResidual_rankTrace
    hn H hH hβ P hP hPP hPG F hF hspan S hcount hρ hd hsmall hsep hres

/-- Literal complete physical damped rank-sensitive observable and band consumer. -/
theorem grtt_physicalDamped_literal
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
    (∀ (A : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
      (a b : ℝ), a≤b →
      (∀ X, a*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re) →
      (∀ X, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (A X)).re≤b*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) →
      |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (A.comp P)-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (A.comp
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
          (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) S))|≤
        (b-a)*(ρ/d)*(r:ℝ)) ∧
    ∀ B : Finset (Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)),
      |Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp P)-
        Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceCompression (Qatlib.Concepts.GibbsSource.SpectralGeom.hermEnergyBand H hH B)).comp
          (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
            (physicalCkgDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) S))|≤
        (ρ/d)*min (r:ℝ) ((B.card:ℝ)^2) := by
  exact physicalLocalPauliCkgDamped_centeredResidual_rankTrace
    hn H hH hβ P hP hPP hPG F hF hspan S hcount hρ hd hsmall hsep hres

#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_positiveSpectralCut_energy_pos
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_positiveSpectralCut_rank_le
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_eigenvalues_abs_le_of_norm_bound
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_effect_trace_difference_upper
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_equalRank_effect_trace_bound
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_equalRank_observable_trace_bound
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_equalRank_projection_trace_bound
#print axioms Qatlib.Concepts.GibbsSource.SpectralGeom.source_centeredResidual_observable_trace_certificate
#print axioms physicalLocalPauliCkgPlain_centeredResidual_rankTrace
#print axioms physicalLocalPauliCkgDamped_centeredResidual_rankTrace
#print axioms grtt_fixture_norm_bound
#print axioms grtt_sharp_effect_consumer
#print axioms grtt_shifted_observable_sharp
#print axioms grtt_unequal_rank_shift_rejected
#print axioms grtt_rank_factor_rejected
#print axioms grtt_wide_projection_consumer
#print axioms grtt_sixMode_budget

end QuantumAlgorithmResearchTests

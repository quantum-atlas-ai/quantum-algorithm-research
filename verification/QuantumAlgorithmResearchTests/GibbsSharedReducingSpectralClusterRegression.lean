import QuantumAlgorithmResearch.GibbsParentHamiltonian.SharedReducingSpectralCluster
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ExchangeCellFrame
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
import Qatlib.Concepts.GibbsSource.SourceForms.FullPhysicalSource
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.BlockSpectralCertification
import Qatlib.Concepts.GibbsSource.SpectralGeom.CompressedObservableTransport
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralBandLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.LowSpectralTraceLeakage
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame


/-! Actual common clusters, genuine complex trial coordinates, the original
six Pauli exchange-cell sources, and necessary-condition countermodels. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

private def leftMode : Operator 2 := matUnit 0 1 1
private def rightMode : Operator 2 := matUnit 1 0 1
private def upperMode : Operator 2 := matUnit 1 1 1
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

private noncomputable def actualParent (b : ℝ) : Operator 2 →ₗ[ℂ] Operator 2 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne leftMode+(2:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne rightMode+(b:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne upperMode

private theorem actualParent_apply (b : ℝ) (X : Operator 2) :
    actualParent b X=X 0 1 • leftMode+(2*X 1 0) • rightMode+((b:ℂ)*X 1 1) • upperMode := by
  simp [actualParent, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, upperMode, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left,
    smul_smul]
private theorem actualParent_selfAdjoint (b : ℝ) : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (actualParent b) := by
  intro X Y
  simp only [actualParent, LinearMap.add_apply, LinearMap.smul_apply,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, star_ofNat, Qatlib.Concepts.GibbsSource.CkgBounds.star_ofReal]
  have hW (W : Operator 2) :
      Matrix.trace ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne W X).conjTranspose*Y)=
        Matrix.trace (X.conjTranspose*Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne W Y) :=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint W X Y
  rw [hW leftMode, hW rightMode, hW upperMode]

private theorem actualParent_energy (b : ℝ) (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (actualParent b X)).re=
      Complex.normSq (X 0 1)+2*Complex.normSq (X 1 0)+b*Complex.normSq (X 1 1) := by
  simp [actualParent_apply, leftMode, rightMode, upperMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,
    matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring
private theorem actualParent_nonneg (b : ℝ) (hb : 0≤b) (X : Operator 2) :
    0≤(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (actualParent b X)).re := by
  rw [actualParent_energy]
  have hm := mul_nonneg hb (Complex.normSq_nonneg (X 1 1))
  nlinarith [Complex.normSq_nonneg (X 0 1), Complex.normSq_nonneg (X 1 0)]
private theorem actualParent_kernel (b : ℝ) (hb : b≠0) (X : Operator 2)
    (hX : actualParent b X=0) : ∃ a : ℂ, X=a • matUnit 0 0 1 := by
  have h01 := congrArg (fun Y : Operator 2 => Y 0 1) hX
  have h10 := congrArg (fun Y : Operator 2 => Y 1 0) hX
  have h11 := congrArg (fun Y : Operator 2 => Y 1 1) hX
  simp [actualParent_apply, leftMode, rightMode, upperMode, matUnit_apply] at h01 h10 h11
  have h110 : X 1 1=0 := h11.resolve_left hb
  refine ⟨X 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matUnit_apply, h01, h10, h110]

private theorem actualParent_commute (b : ℝ) (X : Operator 2) :
    actualParent b (pairProjection X)=pairProjection (actualParent b X) := by
  simp [actualParent_apply, pairProjection_apply, leftMode, rightMode, upperMode, matUnit_apply]
private theorem actualParent_common (b c : ℝ) (X : Operator 2) :
    actualParent b (pairProjection X)=actualParent c (pairProjection X) := by
  simp [actualParent_apply, pairProjection_apply, leftMode, rightMode, upperMode, matUnit_apply]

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
private theorem nonorthogonalCoordinates_injective : Function.Injective nonorthogonalCoordinates := by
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
    simp [pairProjection_apply, nonorthogonalCoordinates_apply, leftMode, rightMode, matUnit_apply]
  · rintro X ⟨Y, rfl⟩
    refine ⟨![Y 0 1, (Y 1 0-Y 0 1)/2], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonorthogonalCoordinates_apply, pairProjection_apply, leftMode, rightMode, matUnit_apply]
    ring

/-- The trial basis is genuinely nonorthogonal and admits arbitrary complex inputs. -/
theorem gsrc_actual_Gram (v : Fin 2 → ℂ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (nonorthogonalCoordinates v) (nonorthogonalCoordinates v)).re=
      Complex.normSq (v 0)+Complex.normSq (v 0+2*v 1) := by
  simp [nonorthogonalCoordinates_apply, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,
    matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem gsrc_nonorthogonal_complex_coordinates :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (nonorthogonalCoordinates ![1,0]) (nonorthogonalCoordinates ![0,1])=2 ∧
    nonorthogonalCoordinates ![Complex.I,0]=Complex.I • (leftMode+rightMode) := by
  constructor
  · norm_num [nonorthogonalCoordinates_apply, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner,
      matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [nonorthogonalCoordinates_apply, smul_add]

private theorem actualLow_count (b : ℝ) (hb : 3<b) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes (actualParent b) (actualParent_selfAdjoint b) 3).card=2 := by
  have hcount := Qatlib.Concepts.GibbsSource.SpectralGeom.source_lowSpectral_count_of_blocks (actualParent b) pairProjection
    (actualParent_selfAdjoint b) pairProjection_selfAdjoint pairProjection_idempotent
    (matUnit 0 0 1)
    (by simp [actualParent_apply, matUnit_apply])
    (by simp [pairProjection_apply, matUnit_apply])
    (actualParent_nonneg b (by linarith))
    (actualParent_kernel b (by linarith)) (lam:=2) (μ:=b) (t:=3) (by norm_num) hb
    (fun X => by
      rw [actualParent_energy]
      simp [pairProjection_apply, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply,
        Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re]
      nlinarith [sq_nonneg (X 0 1).re, sq_nonneg (X 0 1).im])
    (fun X hPX hGX => by
      have h01 := congrArg (fun Y : Operator 2 => Y 0 1) hPX
      have h10 := congrArg (fun Y : Operator 2 => Y 1 0) hPX
      simp [pairProjection_apply, leftMode, rightMode, matUnit_apply] at h01 h10
      have h00 : X 0 0=0 := by simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, star_one, one_mul] using hGX
      rw [actualParent_energy]
      simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, Fin.sum_univ_two, h01, h10, h00])
  simpa only [pairProjection_rank] using hcount

private theorem actualLow_separation (b : ℝ) (hb : 0≤b)
    (i : Fin 2 × Fin 2)
    (hi : i∉Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes (actualParent b) (actualParent_selfAdjoint b) 3)
    (hne : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (actualParent b) (actualParent_selfAdjoint b) i≠0) :
    (1:ℝ)^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (actualParent b) (actualParent_selfAdjoint b) i-3/2)^2 := by
  have hnonneg := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues_nonneg (actualParent b) (actualParent_selfAdjoint b)
    (actualParent_nonneg b hb) i
  have hpos : 0<Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (actualParent b) (actualParent_selfAdjoint b) i :=
    lt_of_le_of_ne hnonneg hne.symm
  have hgt : 3<Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (actualParent b) (actualParent_selfAdjoint b) i := by
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, le_of_not_gt h⟩)
  nlinarith

private theorem actualResidual (b : ℝ) (v : Fin 2 → ℂ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (actualParent b (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)
      (actualParent b (nonorthogonalCoordinates v)-(3/2:ℂ) • nonorthogonalCoordinates v)).re=
      (1/2:ℝ)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (nonorthogonalCoordinates v) (nonorthogonalCoordinates v)).re := by
  rw [gsrc_actual_Gram]
  simp [actualParent_apply, nonorthogonalCoordinates_apply, leftMode, rightMode,
    upperMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem actualLow_in_block (b : ℝ) (hb : 3<b) (X : Operator 2) :
    pairProjection (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection (actualParent b) (actualParent_selfAdjoint b) 3 X)=
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection (actualParent b) (actualParent_selfAdjoint b) 3 X := by
  apply source_centeredResidual_positiveLow_reducing_block
    (actualParent b) pairProjection pairProjection (actualParent_selfAdjoint b)
    pairProjection_selfAdjoint pairProjection_selfAdjoint
    pairProjection_idempotent pairProjection_idempotent pairProjection_idempotent
    (actualParent_commute b) (matUnit 0 0 1)
    (by simp [pairProjection_apply, matUnit_apply])
    (actualParent_kernel b (by linarith)) nonorthogonalCoordinates
    nonorthogonalCoordinates_injective nonorthogonalCoordinates_range 3 (actualLow_count b hb)
    (c:=3/2) (ρ:=1/2) (d:=1) (by norm_num) (by norm_num) (by norm_num)
    (actualLow_separation b (by linarith)) _ X
  intro v
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using (actualResidual b v).le

/-- Different actual exterior spectra are allowed while the common low
projection, internal parent, and genuine first positive gap agree. -/
theorem gsrc_actual_two_parent_certificate :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection (actualParent 10) (actualParent_selfAdjoint 10) 3=
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection (actualParent 20) (actualParent_selfAdjoint 20) 3 ∧
    (actualParent 10).comp
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection (actualParent 10) (actualParent_selfAdjoint 10) 3)=
    (actualParent 20).comp
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection (actualParent 20) (actualParent_selfAdjoint 20) 3) ∧
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (actualParent 10) (actualParent_selfAdjoint 10)=
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (actualParent 20) (actualParent_selfAdjoint 20) := by
  have h := source_centeredResidual_shared_positiveLow
    (actualParent 10) (actualParent 20) pairProjection pairProjection
    (actualParent_selfAdjoint 10) (actualParent_selfAdjoint 20)
    pairProjection_selfAdjoint pairProjection_selfAdjoint
    pairProjection_idempotent pairProjection_idempotent pairProjection_idempotent
    (actualParent_commute 10) (actualParent_commute 20) (actualParent_common 10 20)
    (matUnit 0 0 1) (by simp [pairProjection_apply, matUnit_apply])
    (actualParent_kernel 10 (by norm_num)) (actualParent_kernel 20 (by norm_num))
    (by norm_num : 0<2) nonorthogonalCoordinates nonorthogonalCoordinates_injective
    nonorthogonalCoordinates_range 3 (actualLow_count 10 (by norm_num))
    (actualLow_count 20 (by norm_num)) (cL:=3/2) (ρL:=1/2) (dL:=1)
    (cM:=3/2) (ρM:=1/2) (dM:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (actualLow_separation 10 (by norm_num)) (actualLow_separation 20 (by norm_num))
    (fun v => by simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using (actualResidual 10 v).le)
    (fun v => by simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using (actualResidual 20 v).le)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem gsrc_actual_parents_differ : actualParent 10≠actualParent 20 := by
  intro h
  have he := LinearMap.congr_fun h upperMode
  have hz := congrArg (fun X : Operator 2 => X 1 1) he
  norm_num [actualParent_apply, upperMode, leftMode, rightMode, matUnit_apply] at hz

theorem gsrc_actual_internal_ordered (k : Fin (Fintype.card (Fin 2 × Fin 2))) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection (actualParent 10) (actualParent_selfAdjoint 10) 3)
        (actualParent 10) 4)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint _ _
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_selfAdjoint _ (actualParent_selfAdjoint 10) _)
        (actualParent_selfAdjoint 10) 4) k=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceOrderedEigenvalue
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection (actualParent 20) (actualParent_selfAdjoint 20) 3)
        (actualParent 20) 4)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceLiftedCompression_selfAdjoint _ _
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_selfAdjoint _ (actualParent_selfAdjoint 20) _)
        (actualParent_selfAdjoint 20) 4) k :=
  source_sharedBlock_positiveLow_ordered_eq _ _ pairProjection
    (actualParent_selfAdjoint 10) (actualParent_selfAdjoint 20) 3 4
    (actualLow_in_block 10 (by norm_num)) (actualLow_in_block 20 (by norm_num))
    (actualParent_common 10 20) k


private theorem identity_selfAdjoint :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2) := by
  intro X Y
  rfl
private noncomputable def degenerateVector (i : Fin 2 × Fin 2) : Operator 2 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator LinearMap.id identity_selfAdjoint i
private theorem identity_eigenvalue (i : Fin 2 × Fin 2) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2) identity_selfAdjoint i=1 := by
  have h := congrArg (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (degenerateVector i))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2) identity_selfAdjoint i)
  change Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (degenerateVector i) (degenerateVector i)=
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (degenerateVector i)
      ((Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues LinearMap.id identity_selfAdjoint i:ℂ) • degenerateVector i) at h
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, degenerateVector, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_inner, ite_true, mul_one] at h
  exact_mod_cast h.symm

/-- A closed positive cutoff retains all four copies of the repeated value one. -/
theorem gsrc_degenerate_saturated_count :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2)
      identity_selfAdjoint 1).card=4 := by
  simp [Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes, identity_eigenvalue]

theorem gsrc_degenerate_saturated_projection :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2)
      identity_selfAdjoint 1=LinearMap.id := by
  apply LinearMap.ext
  intro X
  apply source_eq_of_eigenoperator_coefficients LinearMap.id identity_selfAdjoint
  intro i
  change Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator LinearMap.id identity_selfAdjoint i)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut LinearMap.id identity_selfAdjoint
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes LinearMap.id identity_selfAdjoint 1) X)=_
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_coefficient]
  simp [Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes, identity_eigenvalue]

private theorem test_hsInner_add_left (A B C : Operator 2) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (A+B) C=Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A C+Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner B C := by
  simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, add_mul, Matrix.trace_add]
private theorem test_hsInner_add_right (A B C : Operator 2) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A (B+C)=Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A B+Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A C := by
  simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, mul_add, Matrix.trace_add]
private noncomputable def degenerateMix : Operator 2 →ₗ[ℂ] Operator 2 :=
  (1/2:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne (degenerateVector (0,0)+degenerateVector (0,1))
private theorem degenerateMix_selfAdjoint : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint degenerateMix := by
  intro X Y
  change Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner ((1/2:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne _ X) Y=
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X ((1/2:ℂ) • Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne _ Y)
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint]
  norm_num
private theorem degenerateMix_inner :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (degenerateVector (0,0)+degenerateVector (0,1))
      (degenerateVector (0,0)+degenerateVector (0,1))=2 := by
  rw [test_hsInner_add_left, test_hsInner_add_right, test_hsInner_add_right]
  norm_num [degenerateVector, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_inner]
private theorem degenerateMix_idempotent (X : Operator 2) :
    degenerateMix (degenerateMix X)=degenerateMix X := by
  let V : Operator 2 := degenerateVector (0,0) + degenerateVector (0,1)
  have hVV : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner V V = 2 := degenerateMix_inner
  change (1/2:ℂ) • (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner V ((1/2:ℂ) • (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner V X • V)) • V) =
    (1/2:ℂ) • (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner V X • V)
  rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, hVV]
  simp only [smul_smul]
  apply congrArg (fun z : ℂ => z • V)
  ring

/-- The actual identity parent commutes with this nontrivial orthogonal
projection, but an index cut through its repeated eigenvalue fails to commute. -/
theorem gsrc_unsaturated_degenerate_cut_rejected :
    Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint degenerateMix ∧
    (∀ X, degenerateMix (degenerateMix X)=degenerateMix X) ∧
    (∀ X, (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2) (degenerateMix X)=
      degenerateMix ((LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2) X)) ∧
    ¬ (∀ X, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut LinearMap.id identity_selfAdjoint {(0,0)} (degenerateMix X)=
      degenerateMix (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut LinearMap.id identity_selfAdjoint {(0,0)} X)) := by
  refine ⟨degenerateMix_selfAdjoint, degenerateMix_idempotent, (fun _ => rfl), ?_⟩
  intro hc
  have h := congrArg (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (degenerateVector (0,1))) (hc (degenerateVector (0,0)))
  change Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator LinearMap.id identity_selfAdjoint (0,1))
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut LinearMap.id identity_selfAdjoint {(0,0)}
        (degenerateMix (degenerateVector (0,0))))=_
    at h
  rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_coefficient] at h
  norm_num [degenerateMix, degenerateVector, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne,
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSpectralCut_eigenoperator, test_hsInner_add_left, test_hsInner_add_right,
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_inner, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right] at h

/-- At full projection distance one, the target range can be orthogonal to
the shared reducing block even with equal ranks and commuting projections. -/
theorem gsrc_angle_one_containment_rejected :
    (∀ X : Operator 2,
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne leftMode X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne rightMode X)
        (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne leftMode X-Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne rightMode X)).re≤
      (1:ℝ)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re) ∧
    (∀ X, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne rightMode (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne leftMode X)=
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne leftMode (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne rightMode X)) ∧
    ¬ (∀ X, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne leftMode (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne rightMode X)=Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne rightMode X) := by
  constructor
  · intro X
    simp [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re]
    nlinarith [sq_nonneg (X 0 0).re, sq_nonneg (X 0 0).im,
      sq_nonneg (X 1 1).re, sq_nonneg (X 1 1).im]
  constructor
  · intro X
    simp [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply]
  · intro h
    have he := congrArg (fun X : Operator 2 => X 1 0) (h rightMode)
    norm_num [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, rightMode, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply] at he


private noncomputable def firstProjection : Operator 2 →ₗ[ℂ] Operator 2 :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne leftMode
private theorem firstProjection_apply (X : Operator 2) :
    firstProjection X=X 0 1 • leftMode := by
  simp [firstProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne, leftMode, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left]
private theorem firstProjection_idempotent (X : Operator 2) :
    firstProjection (firstProjection X)=firstProjection X := by
  simp [firstProjection_apply, leftMode, matUnit_apply]
private theorem firstProjection_rank :
    Module.finrank ℂ (LinearMap.range firstProjection)=1 := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_eq_finrank_range firstProjection firstProjection_idempotent
  have ht : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace firstProjection=1 := by
    rw [firstProjection, Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace_rankOne]
    norm_num [leftMode, Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, matUnit_apply]
  rw [ht] at h
  exact_mod_cast h.symm
private noncomputable def lineCoordinates : (Fin 1 → ℂ) →ₗ[ℂ] Operator 2 where
  toFun v := v 0 • leftMode
  map_add' u v := by simp [add_smul]
  map_smul' c v := by simp [smul_smul]
private theorem lineCoordinates_injective : Function.Injective lineCoordinates := by
  intro u v h
  have he := congrArg (fun X : Operator 2 => X 0 1) h
  change (u 0 • leftMode) 0 1=(v 0 • leftMode) 0 1 at he
  simp [leftMode, matUnit_apply] at he
  funext i
  fin_cases i
  exact he
private theorem lineCoordinates_range :
    LinearMap.range lineCoordinates=LinearMap.range firstProjection := by
  apply le_antisymm
  · rintro X ⟨v, rfl⟩
    refine ⟨lineCoordinates v, ?_⟩
    simp [firstProjection_apply, lineCoordinates, leftMode, matUnit_apply]
  · rintro X ⟨Y, rfl⟩
    exact ⟨fun _ => Y 0 1, (firstProjection_apply Y).symm⟩

private theorem actualFirst_count (b : ℝ) (hb : 3<b) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes (actualParent b) (actualParent_selfAdjoint b) (3/2)).card=1 := by
  have hcount := Qatlib.Concepts.GibbsSource.SpectralGeom.source_lowSpectral_count_of_blocks (actualParent b) firstProjection
    (actualParent_selfAdjoint b) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint leftMode) firstProjection_idempotent
    (matUnit 0 0 1)
    (by simp [actualParent_apply, matUnit_apply])
    (by simp [firstProjection_apply, matUnit_apply])
    (actualParent_nonneg b (by linarith))
    (actualParent_kernel b (by linarith)) (lam:=1) (μ:=2) (t:=3/2) (by norm_num) (by norm_num)
    (fun X => by
      rw [actualParent_energy]
      simp [firstProjection_apply, leftMode, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, matUnit_apply,
        Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re])
    (fun X hPX hGX => by
      have h01 := congrArg (fun Y : Operator 2 => Y 0 1) hPX
      simp [firstProjection_apply, leftMode, matUnit_apply] at h01
      have h00 : X 0 0=0 := by simpa only [Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_matUnit_left, star_one, one_mul] using hGX
      rw [actualParent_energy]
      simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re_sum, Fin.sum_univ_two, h01, h00, Complex.normSq_zero]
      nlinarith [Complex.normSq_nonneg (X 1 1)])
  simpa only [firstProjection_rank] using hcount

private theorem actualFirst_separation (b : ℝ) (hb : 0≤b)
    (i : Fin 2 × Fin 2)
    (hi : i∉Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes (actualParent b) (actualParent_selfAdjoint b) (3/2))
    (hne : Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (actualParent b) (actualParent_selfAdjoint b) i≠0) :
    (1/2:ℝ)^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (actualParent b) (actualParent_selfAdjoint b) i-1)^2 := by
  have hnonneg := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues_nonneg (actualParent b) (actualParent_selfAdjoint b)
    (actualParent_nonneg b hb) i
  have hpos := lt_of_le_of_ne hnonneg hne.symm
  have hgt : 3/2<Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (actualParent b) (actualParent_selfAdjoint b) i := by
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, le_of_not_gt h⟩)
  nlinarith

private theorem actualFirst_residual (b : ℝ) (v : Fin 1 → ℂ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (actualParent b (lineCoordinates v)-(1:ℂ) • lineCoordinates v)
      (actualParent b (lineCoordinates v)-(1:ℂ) • lineCoordinates v)).re≤
      (0:ℝ)^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (lineCoordinates v) (lineCoordinates v)).re := by
  have he : actualParent b (lineCoordinates v)=lineCoordinates v := by
    simp [lineCoordinates, actualParent_apply, leftMode, rightMode, upperMode, matUnit_apply]
  simp [he, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]

/-- Actual rank-one certified clusters identify the complete first-positive
spectral projectors on the full operator space. -/
theorem gsrc_actual_first_gap_and_projection :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (actualParent 10) (actualParent_selfAdjoint 10)=
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (actualParent 20) (actualParent_selfAdjoint 20) ∧
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection (actualParent 10) (actualParent_selfAdjoint 10)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (actualParent 10) (actualParent_selfAdjoint 10))=
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection (actualParent 20) (actualParent_selfAdjoint 20)
      (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap (actualParent 20) (actualParent_selfAdjoint 20)) := by
  have h := source_centeredResidual_shared_positiveLow
    (actualParent 10) (actualParent 20) firstProjection pairProjection
    (actualParent_selfAdjoint 10) (actualParent_selfAdjoint 20)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceRankOne_selfAdjoint leftMode) pairProjection_selfAdjoint
    firstProjection_idempotent pairProjection_idempotent
    (fun X => by simp [pairProjection_apply, firstProjection_apply, leftMode, rightMode, matUnit_apply])
    (actualParent_commute 10) (actualParent_commute 20) (actualParent_common 10 20)
    (matUnit 0 0 1) (by simp [firstProjection_apply, matUnit_apply])
    (actualParent_kernel 10 (by norm_num)) (actualParent_kernel 20 (by norm_num))
    (by norm_num : 0<1) lineCoordinates lineCoordinates_injective lineCoordinates_range (3/2)
    (actualFirst_count 10 (by norm_num)) (actualFirst_count 20 (by norm_num))
    (cL:=1) (ρL:=0) (dL:=1/2) (cM:=1) (ρM:=0) (dM:=1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (actualFirst_separation 10 (by norm_num)) (actualFirst_separation 20 (by norm_num))
    (fun v => by simpa only [Complex.ofReal_one] using actualFirst_residual 10 v)
    (fun v => by simpa only [Complex.ofReal_one] using actualFirst_residual 20 v)
  exact ⟨h.2.2.1, h.2.2.2 rfl⟩

private theorem exchange_sparse (p : Fin 6) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalEnergyProposal Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalBasis
      (complexClosureMix Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) p)) := by
  rw [ExchangeCell.originalMode]
  apply Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse_smul
  exact Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse_reindex_of_rows_cols Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.equiv _
    (ExchangeCell.directMode_sparse p).1 (ExchangeCell.directMode_sparse p).2

/-- All six original normalized physical Pauli sources give an actual common
reducing population block for every real temperature parameter and energy table. -/
theorem gsrc_exchange_population
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) → ℝ) (β : ℝ) :
    let H := Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian lam
    let hH := Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian_hermitian lam
    let Q := sourcePhysicalPopulationProjection Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalBasis
    (∀ X, physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) (Q X)=
      Q (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X)) ∧
    (∀ X, physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) (Q X)=
      Q (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X)) ∧
    (∀ X, physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) (Q X)=
      physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) (Q X)) :=
  physicalCkg_chosenMonomial_population (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian lam)
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian_hermitian lam) Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalBasis lam
    Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalBasis_unitary rfl β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
    Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix ExchangeCell.mix_isometry exchange_sparse

/-- The concrete exchange cell consumes all original normalized Pauli sources.
Actual spectral intervals and the arbitrary complex trial Gram remain explicit. -/
theorem gsrc_exchange_centered_actual_cluster
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) → ℝ) {β : ℝ} (hβ : 0<β)
    (P : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2))
    (hP : Qatlib.Concepts.GibbsSource.SpectralGeom.SourceSelfAdjoint P) (hPP : ∀ X, P (P X)=P X)
    (hPG : P (CFC.sqrt (hermGibbs (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian lam) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian_hermitian lam) β))=0)
    (hpopulation : ∀ X, sourcePhysicalPopulationProjection Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalBasis (P X)=P X)
    {r : ℕ} (hr : 0<r)
    (F : (Fin r → ℂ) →ₗ[ℂ] Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2))
    (hF : Function.Injective F) (hspan : LinearMap.range F=LinearMap.range P)
    (t : ℝ) :
    let L := physicalCkgPlainParentOp (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian lam) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian_hermitian lam) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
    let M := physicalCkgDampedParentOp (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian lam) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian_hermitian lam) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
    let hL := physicalCkgPlainParentOp_selfAdjoint (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian lam) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian_hermitian lam) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
    let hM := physicalCkgDampedParentOp_selfAdjoint (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian lam) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian_hermitian lam) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
    ∀ (_ : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t).card=r)
      (_ : (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes M hM t).card=r)
      {cL ρL dL cM ρM dM : ℝ},
    0≤ρL → 0<dL → ρL<dL → 0≤ρM → 0<dM → ρM<dM →
    (∀ i, i∉Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes L hL t → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i≠0 →
      dL^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues L hL i-cL)^2) →
    (∀ i, i∉Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowModes M hM t → Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues M hM i≠0 →
      dM^2≤(Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues M hM i-cM)^2) →
    (∀ v, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (L (F v)-(cL:ℂ) • F v) (L (F v)-(cL:ℂ) • F v)).re≤
      ρL^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) →
    (∀ v, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (M (F v)-(cM:ℂ) • F v) (M (F v)-(cM:ℂ) • F v)).re≤
      ρM^2*(Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (F v) (F v)).re) →
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t=Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t ∧
    L.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL t)=M.comp (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM t) ∧
    physicalLocalPauliCkgPlainPositiveGap 2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian lam) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian_hermitian lam) β=
      physicalLocalPauliCkgDampedPositiveGap 2 (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian lam) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian_hermitian lam) β ∧
    (r=1 → Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection L hL (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap L hL)=
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveLowProjection M hM (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap M hM)) := by
  exact physicalLocalPauliCkg_chosenMonomial_shared_positiveLow
    (by decide : 0<2) (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian lam)
    (Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalHamiltonian_hermitian lam) Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalBasis lam
    Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.physicalBasis_unitary rfl hβ Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.mix
    ExchangeCell.mix_isometry exchange_sparse P hP hPP hPG hpopulation hr F hF hspan t

#print axioms gsrc_actual_Gram
#print axioms gsrc_nonorthogonal_complex_coordinates
#print axioms gsrc_actual_two_parent_certificate
#print axioms gsrc_actual_parents_differ
#print axioms gsrc_actual_internal_ordered
#print axioms gsrc_degenerate_saturated_count
#print axioms gsrc_degenerate_saturated_projection
#print axioms gsrc_unsaturated_degenerate_cut_rejected
#print axioms gsrc_angle_one_containment_rejected
#print axioms gsrc_actual_first_gap_and_projection
#print axioms gsrc_exchange_population
#print axioms gsrc_exchange_centered_actual_cluster

end QuantumAlgorithmResearchTests

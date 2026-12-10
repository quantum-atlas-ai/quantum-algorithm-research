module

public import QuantumAlgorithmResearch.MultivarNorm.CompactGradeEvaluationData
public import QuantumAlgorithmResearch.MultivarNorm.CompactGradeProgram
public import Mathlib.Data.Nat.Log
public import Qatlib.Concepts.BlockEncoding.Basic

@[expose] public section

open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Papers.PolyTransform26.ResidualCert
open Qatlib.Concepts.BlockEncoding.Encoding.IsIsometry

/-! # Certified spectral-norm evaluation of all response grades

Rational root upper approximations give diagonal contractions of the exact
orthonormal frames, so the error has no column-count factor. Actual coefficient
sums determine one Q-approximation tolerance for the whole packet. The final
matrix tables are evaluated from that same stored Q approximation. Precision
is bounded logarithmically in actual rational denominators; a polynomial
bound on all generated bit heights and a certified source-Q producer remain
separate obligations.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

theorem compact_eval_metric_norm_sq {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (u : CompactMetricVector r) :
    ((compactMetricPair G u u).re : ℝ)=‖compactMetricImage Q u‖^2 := by
  have h := congrArg Complex.re (compact_metric_pair_embed Q G hG u u)
  rw [inner_self_eq_norm_sq_to_K] at h
  change ((compactMetricPair G u u).re : ℝ)=((‖compactMetricImage Q u‖ : ℂ)^2).re at h
  simpa only [← Complex.ofReal_pow,Complex.ofReal_re] using h

theorem compact_eval_metric_root_eq_norm {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (u : CompactMetricVector r) :
    Real.sqrt ((compactMetricPair G u u).re : ℝ)=‖compactMetricImage Q u‖ := by
  rw [compact_eval_metric_norm_sq Q G hG,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem compact_eval_normalized_metric_norm {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (u : CompactMetricVector r)
    (hu : compactMetricPair G u u ≠ 0) : ‖compactMetricUnitColumn Q G u‖=1 := by
  rw [compactMetricUnitColumn,compact_eval_metric_root_eq_norm Q G hG]
  exact norm_smul_inv_norm (by
    intro hz
    exact hu ((compact_metric_norm_zero Q G hG u).mpr hz))

theorem compact_eval_metric_norm_pos {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (u : CompactMetricVector r)
    (hu : compactMetricPair G u u ≠ 0) : 0 < (compactMetricPair G u u).re := by
  have hn : compactMetricImage Q u ≠ 0 := by
    intro hz
    exact hu ((compact_metric_norm_zero Q G hG u).mpr hz)
  have h : (0 : ℝ) < ((compactMetricPair G u u).re : ℝ) := by
    rw [compact_eval_metric_norm_sq Q G hG]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  exact_mod_cast h
theorem compact_eval_normalized_metric_orthonormal {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (us : Vector (CompactMetricVector r) c)
    (ho : Pairwise (fun i j : Fin c => inner ℂ (compactMetricImage Q us[i]) (compactMetricImage Q us[j])=0)) :
    Orthonormal ℂ (fun i : {i : Fin c // (compactMetricMask G us)[i]=true} => compactMetricUnitColumn Q G us[i.val]) := by
  constructor
  · intro i
    apply compact_eval_normalized_metric_norm Q G hG
    intro hz
    exact ((compact_metric_mask_correct Q G hG us i.val).mp i.property)
      ((compact_metric_norm_zero Q G hG us[i.val]).mp hz)
  · intro i j hij
    have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    simp only [compactMetricUnitColumn,inner_smul_left,inner_smul_right,ho hne,mul_zero]

theorem compact_eval_normalized_metric_frame_isometry {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (us : Vector (CompactMetricVector r) c)
    (ho : Pairwise (fun i j : Fin c => inner ℂ (compactMetricImage Q us[i]) (compactMetricImage Q us[j])=0)) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (compactMetricUnitFrame Q G us) := by
  have h := orthonormal_iff_ite.mp (compact_eval_normalized_metric_orthonormal Q G hG us ho)
  ext i j
  simpa [compactMetricUnitFrame,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm] using h i j

theorem compact_eval_normalized_metric_reconstruct {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (u : CompactMetricVector r) :
    (‖compactMetricImage Q u‖ : ℂ) • compactMetricUnitColumn Q G u=compactMetricImage Q u := by
  rw [compactMetricUnitColumn,compact_eval_metric_root_eq_norm Q G hG]
  by_cases hz : compactMetricImage Q u=0
  · simp [hz]
  · have hn : (‖compactMetricImage Q u‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul]

theorem compact_eval_normalized_metric_span {I : Type} {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (us : I → CompactMetricVector r) :
    Submodule.span ℂ (Set.range (fun i => compactMetricUnitColumn Q G (us i)))=
      Submodule.span ℂ (Set.range (fun i => compactMetricImage Q (us i))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    change compactMetricImage Q (us i) ∈ _
    rw [← compact_eval_normalized_metric_reconstruct Q G hG (us i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem compact_eval_approximate_metric_image {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r) (η : ℚ)
    (u : CompactMetricVector r) :
    compactMetricImage Q (compactMetricApproxColumn G η u)=
      ((rationalSqrtUpper (compactMetricPair G u u).re
        (rationalSqrtPrecision (compactMetricPair G u u).re η) : ℂ)⁻¹) • compactMetricImage Q u := by
  have hv : compactTailVector (compactMetricApproxColumn G η u)=
      ((rationalSqrtUpper (compactMetricPair G u u).re
        (rationalSqrtPrecision (compactMetricPair G u u).re η) : ℂ)⁻¹) • compactTailVector u := by
    apply WithLp.ofLp_injective
    ext j
    simp [compactMetricApproxColumn,compactTailVector]
  unfold compactMetricImage
  rw [hv,map_smul]

theorem compact_eval_approximate_metric_scaled {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (η : ℚ) (u : CompactMetricVector r) :
    compactMetricImage Q (compactMetricApproxColumn G η u)=
      (compactMetricApproxScale G η u : ℂ) • compactMetricUnitColumn Q G u := by
  rw [compact_eval_approximate_metric_image,← compact_eval_normalized_metric_reconstruct Q G hG u,smul_smul]
  congr 1
  simp only [compactMetricApproxScale,compact_eval_metric_root_eq_norm Q G hG]
  push_cast
  ring

theorem compact_eval_metric_scale_bounds {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (η : ℚ) (hη : 0 < η) (u : CompactMetricVector r)
    (hu : compactMetricPair G u u ≠ 0) :
    0 ≤ compactMetricApproxScale G η u ∧ 1-(η : ℝ) ≤ compactMetricApproxScale G η u ∧ compactMetricApproxScale G η u ≤ 1 := by
  have hs := compact_eval_metric_norm_pos Q G hG u hu
  obtain ⟨hr,_hl,_hu,hlo,hhi⟩ := rationalSqrtUpper_relative hs hη
  exact ⟨div_nonneg (Real.sqrt_nonneg _) hr.le,hlo,hhi⟩

theorem compact_eval_approximate_metric_frame_diagonal {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (η : ℚ) (us : Vector (CompactMetricVector r) c) :
    compactMetricApproxFrame Q G η us=compactMetricUnitFrame Q G us *
      diagonal (fun i : {i : Fin c // (compactMetricMask G us)[i]=true} => (compactMetricApproxScale G η us[i.val] : ℂ)) := by
  ext x i
  rw [Matrix.mul_diagonal]
  simp only [compactMetricApproxFrame,compact_eval_approximate_metric_scaled Q G hG,compactMetricUnitFrame,
    PiLp.smul_apply,smul_eq_mul,mul_comm]

open scoped Matrix.Norms.L2Operator in
theorem compact_eval_approximate_metric_frame_error {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (η : ℚ) (hη : 0 < η)
    (us : Vector (CompactMetricVector r) c)
    (ho : Pairwise (fun i j : Fin c => inner ℂ (compactMetricImage Q us[i]) (compactMetricImage Q us[j])=0)) :
    ‖compactMetricApproxFrame Q G η us-compactMetricUnitFrame Q G us‖ ≤ (η : ℝ) := by
  let I := {i : Fin c // (compactMetricMask G us)[i]=true}
  have hηr : (0 : ℝ) ≤ η := by exact_mod_cast hη.le
  have hn := Qatlib.Concepts.BlockEncoding.Encoding.IsIsometry.norm_le_one (compact_eval_normalized_metric_frame_isometry Q G hG us ho)
  have hd : ‖diagonal (fun i : I => (compactMetricApproxScale G η us[i.val] : ℂ))-1‖ ≤ (η : ℝ) := by
    rw [← Matrix.diagonal_one,Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hηr).mpr
    intro i
    have hui : compactMetricPair G us[i.val] us[i.val] ≠ 0 := by
      intro hz
      exact ((compact_metric_mask_correct Q G hG us i.val).mp i.property)
        ((compact_metric_norm_zero Q G hG us[i.val]).mp hz)
    obtain ⟨h0,hlo,hhi⟩ := compact_eval_metric_scale_bounds Q G hG η hη us[i.val] hui
    change ‖(compactMetricApproxScale G η us[i.val] : ℂ)-1‖ ≤ (η : ℝ)
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hhi)]
    linarith
  rw [compact_eval_approximate_metric_frame_diagonal Q G hG]
  calc
    ‖compactMetricUnitFrame Q G us * diagonal (fun i : I => (compactMetricApproxScale G η us[i.val] : ℂ))-
        compactMetricUnitFrame Q G us‖ =
        ‖compactMetricUnitFrame Q G us * (diagonal (fun i : I => (compactMetricApproxScale G η us[i.val] : ℂ))-1)‖ := by
      rw [Matrix.mul_sub,Matrix.mul_one]
    _ ≤ ‖compactMetricUnitFrame Q G us‖ * ‖diagonal (fun i : I => (compactMetricApproxScale G η us[i.val] : ℂ))-1‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1*(η : ℝ) := mul_le_mul hn hd (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _

open scoped Matrix.Norms.L2Operator in
theorem compact_eval_rectangular_norm_le_sum {I O : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (A : Matrix O I ℂ) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)‖ ≤ _
  calc
    _ ≤ ∑ i, ‖(A *ᵥ WithLp.ofLp x) i‖ := euclidean_norm_le_sum _
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖x j‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact (norm_sum_le _ _).trans (by simp only [norm_mul]; rfl)
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_mul]

theorem compact_eval_metric_evaluate_decode {r c n : ℕ} (mask : Vector Bool c)
    (Qhat : Vector (CompactMetricVector r) n) (vs : Vector (CompactMetricVector r) c) :
    compactMetricFrameDecode mask (compactMetricEvaluate Qhat vs)=compactMetricInputDecode Qhat*compactMetricCoordinates mask vs := by
  ext x i
  simp [compactMetricFrameDecode,compactMetricEvaluate,compactMetricInputDecode,compactMetricCoordinates,Matrix.mul_apply]

theorem compact_eval_metric_coordinate_guard_nonneg {r c : ℕ} (vs : Vector (CompactMetricVector r) c) :
    0 ≤ compactMetricCoordinateGuard vs := by unfold compactMetricCoordinateGuard; positivity

open scoped Matrix.Norms.L2Operator in
theorem compact_eval_metric_coordinates_bound {r c : ℕ} (mask : Vector Bool c)
    (vs : Vector (CompactMetricVector r) c) : ‖compactMetricCoordinates mask vs‖ ≤ (compactMetricCoordinateGuard vs : ℝ) := by
  apply (compact_eval_rectangular_norm_le_sum _).trans
  rw [Finset.sum_comm]
  have hentry (i : Fin c) (t : Fin r) :
      ‖gaussianRationalEmbed vs[i][t]‖ ≤ ((|vs[i][t].re|+|vs[i][t].im| : ℚ) : ℝ) := by
    simpa only [gaussianRationalEmbed_re,gaussianRationalEmbed_im,Rat.cast_add,Rat.cast_abs] using
      Complex.norm_le_abs_re_add_abs_im (gaussianRationalEmbed vs[i][t])
  have he := Fintype.sum_subtype_add_sum_subtype (fun i : Fin c => mask[i]=true)
    (fun i => ∑ t : Fin r, ((|vs[i][t].re|+|vs[i][t].im| : ℚ) : ℝ))
  have hnon : 0 ≤ ∑ i : {i : Fin c // ¬mask[i]=true},
      ∑ t : Fin r, ((|vs[i.val][t].re|+|vs[i.val][t].im| : ℚ) : ℝ) := by positivity
  calc
    _ ≤ ∑ i : {i : Fin c // mask[i]=true},
        ∑ t : Fin r, ((|vs[i.val][t].re|+|vs[i.val][t].im| : ℚ) : ℝ) := by
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun t _ => hentry i.val t))
    _ ≤ ∑ i : Fin c, ∑ t : Fin r, ((|vs[i][t].re|+|vs[i][t].im| : ℚ) : ℝ) := by linarith
    _ = _ := by simp [compactMetricCoordinateGuard]

theorem compact_eval_metric_coordinates_image {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r) (η : ℚ)
    (us : Vector (CompactMetricVector r) c) :
    Q*compactMetricCoordinates (compactMetricMask G us) (compactMetricApproxColumns G η us)=compactMetricApproxFrame Q G η us := by
  ext x i
  have hi := i.property
  simp only [Fin.getElem_fin] at hi
  simp [compactMetricCoordinates,compactMetricApproxColumns,compactMetricApproxFrame,compactMetricImage,hi,
    compactTailVector,Matrix.mul_apply,Matrix.mulVec,dotProduct]

open scoped Matrix.Norms.L2Operator in
theorem compact_eval_metric_evaluate_error {r c n : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (G : GaussianRationalTable r) (hG : compactTailDecode G=Qᴴ*Q)
    (η : ℚ) (hη : 0 < η) (us : Vector (CompactMetricVector r) c)
    (ho : Pairwise (fun i j : Fin c => inner ℂ (compactMetricImage Q us[i]) (compactMetricImage Q us[j])=0))
    (Qhat : Vector (CompactMetricVector r) n) (δ : ℝ) (hδ : 0 ≤ δ)
    (hQ : ‖compactMetricInputDecode Qhat-Q‖ ≤ δ) :
    ‖compactMetricFrameDecode (compactMetricMask G us) (compactMetricEvaluate Qhat (compactMetricApproxColumns G η us))-
      compactMetricUnitFrame Q G us‖ ≤ δ*(compactMetricCoordinateGuard (compactMetricApproxColumns G η us) : ℝ)+(η : ℝ) := by
  rw [compact_eval_metric_evaluate_decode]
  let B := compactMetricCoordinates (compactMetricMask G us) (compactMetricApproxColumns G η us)
  have he : compactMetricInputDecode Qhat*B-compactMetricUnitFrame Q G us=
      (compactMetricInputDecode Qhat-Q)*B+(compactMetricApproxFrame Q G η us-compactMetricUnitFrame Q G us) := by
    rw [Matrix.sub_mul,← compact_eval_metric_coordinates_image]
    change _ = (compactMetricInputDecode Qhat*B-Q*B)+(Q*B-compactMetricUnitFrame Q G us)
    abel
  change ‖compactMetricInputDecode Qhat*B-compactMetricUnitFrame Q G us‖ ≤ _
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add ?_ (compact_eval_approximate_metric_frame_error Q G hG η hη us ho)
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul hQ (compact_eval_metric_coordinates_bound _ _) (norm_nonneg _) hδ)

private theorem compact_eval_matrix_range_cols {I O : Type} [Fintype I] [DecidableEq I] [_unusedFintypeO : Fintype O]
    (M : Matrix O I ℂ) : M.toEuclideanLin.range=
      Submodule.span ℂ (Set.range (fun i => WithLp.toLp 2 (M.col i))) := by
  have he : M.toEuclideanLin.range=(Matrix.toLin' M).range.map
      (WithLp.linearEquiv 2 ℂ (O → ℂ)).symm.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨Matrix.toLin' M y.ofLp,⟨y.ofLp,rfl⟩,rfl⟩
    · rintro ⟨y,⟨z,rfl⟩,rfl⟩
      exact ⟨WithLp.toLp 2 z,rfl⟩
  rw [he,Matrix.range_toLin',Submodule.map_span,← Set.range_comp]
  rfl

theorem compact_eval_normalized_metric_frame_span {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (us : Vector (CompactMetricVector r) c) :
    (compactMetricUnitFrame Q G us).toEuclideanLin.range=
      Submodule.span ℂ (Set.range (fun i : Fin c => compactMetricImage Q us[i])) := by
  rw [compact_eval_matrix_range_cols]
  have he : (fun i : {i : Fin c // (compactMetricMask G us)[i]=true} =>
      WithLp.toLp 2 ((compactMetricUnitFrame Q G us).col i))=
      fun i : {i : Fin c // (compactMetricMask G us)[i]=true} => compactMetricUnitColumn Q G us[i.val] := by
    funext i
    apply WithLp.ofLp_injective
    rfl
  rw [he,compact_eval_normalized_metric_span Q G hG,compact_metric_active_span Q G hG]

private theorem compact_eval_get_map_fin {α β : Type} {n : ℕ} (xs : Vector α n) (f : α → β) (i : Fin n) :
    (xs.map f)[i]=f xs[i] := by simp [Fin.getElem_fin]

theorem compact_eval_grade_plan_coefficients {k r : ℕ} (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (G : GaussianRationalTable r) (D : ℕ) (ε : ℚ) (s : Fin D) :
    (compactGradeEvalPlan v A G D ε).coefficients[s]=
      compactMetricApproxColumns G (ε/2) (compactGradeTables v A G D)[s] := by
  simp [compactGradeEvalPlan]

theorem compact_eval_grade_plan_tolerance_pos {k r : ℕ} (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (G : GaussianRationalTable r) (D : ℕ) (ε : ℚ) (hε : 0 < ε) :
    0 < (compactGradeEvalPlan v A G D ε).tolerance := by
  unfold compactGradeEvalPlan
  apply div_pos hε
  have hκ := Finset.sum_nonneg (fun s (_hs : s ∈ (Finset.univ : Finset (Fin D))) =>
    compact_eval_metric_coordinate_guard_nonneg (compactMetricApproxColumns G (ε/2) (compactGradeTables v A G D)[s]))
  simp only [compact_eval_get_map_fin]
  linarith

theorem compact_eval_grade_plan_tolerance_budget {k r : ℕ} (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (G : GaussianRationalTable r) (D : ℕ) (ε : ℚ)
    (hε : 0 < ε) (s : Fin D) :
    (compactGradeEvalPlan v A G D ε).tolerance*
      compactMetricCoordinateGuard (compactMetricApproxColumns G (ε/2) (compactGradeTables v A G D)[s])+ε/2 ≤ ε := by
  let f := fun t : Fin D => compactMetricCoordinateGuard (compactMetricApproxColumns G (ε/2) (compactGradeTables v A G D)[t])
  let κ := ∑ t : Fin D, f t
  have hκ : 0 ≤ κ := Finset.sum_nonneg (fun t _ => compact_eval_metric_coordinate_guard_nonneg _)
  have hs : f s ≤ κ := Finset.single_le_sum (fun t _ => compact_eval_metric_coordinate_guard_nonneg _) (Finset.mem_univ s)
  have ht : (compactGradeEvalPlan v A G D ε).tolerance=ε/(2*(κ+1)) := by
    simp only [compactGradeEvalPlan,compact_eval_get_map_fin]
    rfl
  rw [ht]
  change ε/(2*(κ+1))*f s+ε/2 ≤ ε
  have he : ε/(2*(κ+1))*κ ≤ ε/2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < 2*(κ+1))).mpr
    nlinarith
  have hp : 0 ≤ ε/(2*(κ+1)) := by positivity
  calc
    _ ≤ ε/(2*(κ+1))*κ+ε/2 := add_le_add (mul_le_mul_of_nonneg_left hs hp) le_rfl
    _ ≤ ε := by linarith

open scoped Matrix.Norms.L2Operator in
theorem compact_eval_grade_plan_error {k r n : ℕ} (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (G : GaussianRationalTable r) (D : ℕ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (hG : compactTailDecode G=Qᴴ*Q)
    (ε : ℚ) (hε : 0 < ε) (s : Fin D)
    (Qhat : Vector (CompactMetricVector r) n)
    (hQ : ‖compactMetricInputDecode Qhat-Q‖ ≤ ((compactGradeEvalPlan v A G D ε).tolerance : ℝ)) :
    ‖compactMetricFrameDecode (compactMetricMask G (compactGradeTables v A G D)[s])
      (compactGradeEvaluate (compactGradeEvalPlan v A G D ε) Qhat)[s]-
      compactMetricUnitFrame Q G (compactGradeTables v A G D)[s]‖ ≤ (ε : ℝ) := by
  have ho := compact_metric_grade_tables_orthogonal Q G hG v A D s
  have hη : 0 < ε/2 := by positivity
  have hδ : (0 : ℝ) ≤ (compactGradeEvalPlan v A G D ε).tolerance := by
    exact_mod_cast (compact_eval_grade_plan_tolerance_pos v A G D ε hε).le
  have hh := compact_eval_metric_evaluate_error Q G hG (ε/2) hη (compactGradeTables v A G D)[s] ho Qhat _ hδ hQ
  have hb : ((compactGradeEvalPlan v A G D ε).tolerance : ℝ)*
      (compactMetricCoordinateGuard (compactMetricApproxColumns G (ε/2) (compactGradeTables v A G D)[s]) : ℝ)+
      ((ε/2 : ℚ) : ℝ) ≤ (ε : ℝ) := by
    exact_mod_cast compact_eval_grade_plan_tolerance_budget v A G D ε hε s
  simpa only [compactGradeEvaluate,compact_eval_get_map_fin,compact_eval_grade_plan_coefficients] using hh.trans hb

private theorem compact_eval_positive_rat_lower_den (q : ℚ) (hq : 0 < q) : 1/(q.den : ℚ) ≤ q := by
  have hn : (1 : ℚ) ≤ q.num := by exact_mod_cast (Int.add_one_le_iff.mpr (Rat.num_pos.mpr hq))
  calc
    1/(q.den : ℚ) ≤ (q.num : ℚ)/(q.den : ℚ) := div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)
    _ = q := q.num_div_den

theorem compact_eval_rational_sqrt_precision_den_bound (s η : ℚ) (hs : 0 < s) (hη : 0 < η) :
    rationalSqrtPrecision s η ≤ (η.den*s.den).log2+1 := by
  have hsd : (0 : ℚ) < s.den := by exact_mod_cast s.pos
  have hηd : (0 : ℚ) < η.den := by exact_mod_cast η.pos
  have hsmall : (1 : ℚ)/s.den ≤ min s 1 := by
    apply le_min (compact_eval_positive_rat_lower_den s hs)
    apply (div_le_one hsd).mpr
    exact_mod_cast s.pos
  have hp : (1 : ℚ)/(η.den*s.den) ≤ η*min s 1 := by
    calc
      _ = (1/(η.den : ℚ))*(1/(s.den : ℚ)) := by ring
      _ ≤ _ := mul_le_mul (compact_eval_positive_rat_lower_den η hη) hsmall (by positivity) hη.le
  have hi : 1/(η*min s 1) ≤ ((η.den*s.den : ℕ) : ℚ) := by
    have hh := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 1/(η.den*s.den)) hp
    simpa [Nat.cast_mul] using hh
  unfold rationalSqrtPrecision dyadicPrecision
  apply Nat.add_le_add_right
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.log_mono_right (Nat.ceil_le.mpr hi)

open scoped Matrix.Norms.L2Operator in
/-- A computed common precision suffices for every actual grade evaluation. -/
theorem compact_grade_evaluation : ∀ (k r n D : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (G : GaussianRationalTable r)
    (Q : Matrix (Fin n) (Fin r) ℂ),
  compactTailDecode G=Qᴴ*Q →
  (∀ w : List (Fin k), w.length=D → matrixWord (fun j : Fin k => compactTailDecode A[j]) w=0) →
  ∀ (ε : ℚ), 0 < ε →
  let plan := compactGradeEvalPlan v A G D ε
  0 < plan.tolerance ∧
  ∀ s : Fin D,
  let us := (compactGradeTables v A G D)[s]
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (compactMetricUnitFrame Q G us) ∧
  (compactMetricUnitFrame Q G us).toEuclideanLin.range=
    responseGrade (compactResponse Q (compactTailVector v) (fun j : Fin k => compactTailDecode A[j])) s ∧
  (∀ i : {i : Fin r // (compactMetricMask G us)[i]=true},
    let δ := (compactMetricPair G us[i.val] us[i.val]).re
    0 < δ ∧ rationalSqrtPrecision δ (ε/2) ≤ ((ε/2).den*δ.den).log2+1) ∧
  ∀ Qhat : Vector (CompactMetricVector r) n,
    ‖compactMetricInputDecode Qhat-Q‖ ≤ (plan.tolerance : ℝ) →
    ‖compactMetricFrameDecode (compactMetricMask G us) (compactGradeEvaluate plan Qhat)[s]-
      compactMetricUnitFrame Q G us‖ ≤ (ε : ℝ) := by
  intro k r n D v A G Q hG hn ε hε
  refine ⟨compact_eval_grade_plan_tolerance_pos v A G D ε hε,?_⟩
  intro s
  have ho := compact_metric_grade_tables_orthogonal Q G hG v A D s
  refine ⟨compact_eval_normalized_metric_frame_isometry Q G hG _ ho,?_,?_,?_⟩
  · rw [compact_eval_normalized_metric_frame_span Q G hG,compact_metric_grade_tables_span Q G hG v A D hn s]
  · intro i
    have hz : compactMetricPair G (compactGradeTables v A G D)[s][i.val]
        (compactGradeTables v A G D)[s][i.val] ≠ 0 := by
      intro hzero
      exact ((compact_metric_mask_correct Q G hG _ i.val).mp i.property)
        ((compact_metric_norm_zero Q G hG _).mp hzero)
    have hp := compact_eval_metric_norm_pos Q G hG _ hz
    exact ⟨hp,compact_eval_rational_sqrt_precision_den_bound _ _ hp (by positivity)⟩
  · intro Qhat hQ
    exact compact_eval_grade_plan_error v A G D Q hG ε hε s Qhat hQ

end QuantumAlgorithmResearch.MultivarNorm

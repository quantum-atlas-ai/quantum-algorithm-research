module

public import QuantumAlgorithmResearch.MultivarNorm.CompactSourceFactorData
public import QuantumAlgorithmResearch.MultivarNorm.CompactGradeEvaluation
public import Qatlib.Concepts.BlockEncoding.Basic

@[expose] public section

open Qatlib.Concepts.GramQueryCore.GramRealization
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Concepts.BlockEncoding.Encoding.IsIsometry

/-! # An actual numerical factor producer, including singular certificates

A single exact factor, fixed before every accuracy request, is approximated
by the stored rational program. The proof compresses an arbitrary Gram factor
into the computed original-metric frame, then pads its inactive rows by zero.
No spectral square-root evaluator is assumed. This certifies numerical output;
complete polynomial bounds on generated bit heights remain separate.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator ComplexOrder


noncomputable def compactSourceFactorFrame {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r) :=
  compactMetricUnitFrame Q G (compactSourceFactorBasis G)

theorem compact_source_factor_identity_decode (r : ℕ) : compactTailDecode (gaussianRationalTable (1 : Matrix (Fin r) (Fin r) GaussianRational))=1 := by
  ext i j
  simp [compactTailDecode,gaussianRationalTableMatrix,gaussianRationalTable,gaussianRationalMatrix,Matrix.one_apply]

theorem compact_source_factor_source_span {r : ℕ} {X : Type} [Fintype X] (Q : Matrix X (Fin r) ℂ)
    (G : GaussianRationalTable r) (hG : compactTailDecode G=Qᴴ*Q) :
    (compactSourceFactorFrame Q G).toEuclideanLin.range=Q.toEuclideanLin.range := by
  rw [compactSourceFactorFrame,compact_eval_normalized_metric_frame_span Q G hG,compactSourceFactorBasis,
    compact_metric_gs_span Q G hG,compact_metric_columns_span,compact_source_factor_identity_decode,Matrix.mul_one]

theorem compact_source_factor_source_isometry {r : ℕ} {X : Type} [Fintype X] (Q : Matrix X (Fin r) ℂ)
    (G : GaussianRationalTable r) (hG : compactTailDecode G=Qᴴ*Q) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (compactSourceFactorFrame Q G) :=
  compact_eval_normalized_metric_frame_isometry Q G hG _ (compact_metric_gs_run_orthogonal Q G hG _ r)

theorem compact_source_factor_frame_fixes {r : ℕ} {X I : Type} [Fintype X] [_unusedDecidableEqX : DecidableEq X] [Fintype I] [DecidableEq I]
    (Q : Matrix X (Fin r) ℂ) (E : Matrix X I ℂ) (hE : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry E)
    (hr : Q.toEuclideanLin.range ≤ E.toEuclideanLin.range) : E*Eᴴ*Q=Q := by
  have he : E*Eᴴ*E=E := by
    change Eᴴ*E=1 at hE
    rw [Matrix.mul_assoc,hE,Matrix.mul_one]
  ext x j
  have hmem : WithLp.toLp 2 (Q.col j) ∈ Q.toEuclideanLin.range := by
    refine ⟨WithLp.toLp 2 (Pi.single j 1),?_⟩
    apply WithLp.ofLp_injective
    change Q *ᵥ Pi.single j 1=Q.col j
    simp [Matrix.mulVec_single]
  obtain ⟨v,hv⟩ := hr hmem
  have hc : E *ᵥ v.ofLp=Q.col j := congrArg WithLp.ofLp hv
  change ((E*Eᴴ) *ᵥ Q.col j) x=Q.col j x
  rw [← hc,Matrix.mulVec_mulVec,he,hc]

theorem compact_source_factor_source_factor_gram {r : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r) (hG : compactTailDecode G=Qᴴ*Q) :
    ((compactSourceFactorFrame Q G)ᴴ*Q)ᴴ*((compactSourceFactorFrame Q G)ᴴ*Q)=compactTailDecode G := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (compactSourceFactorFrame Q G),compact_source_factor_frame_fixes Q _ (compact_source_factor_source_isometry Q G hG) (compact_source_factor_source_span Q G hG).ge,← hG]




noncomputable def compactSourceFactorActiveDecode {r : ℕ} (G : GaussianRationalTable r) (out : GaussianRationalTable r) :
    Matrix {i : Fin r // (compactMetricMask G (compactSourceFactorBasis G))[i]=true} (Fin r) ℂ :=
  fun i j => gaussianRationalEmbed out[i.val][j]

theorem compact_source_factor_source_decode {r : ℕ} (G : GaussianRationalTable r) (ε : ℚ) :
    compactSourceFactorActiveDecode G (compactSourceFactorTable G ε)=
      (compactMetricCoordinates (compactMetricMask G (compactSourceFactorBasis G))
        (compactMetricApproxColumns G (ε/(compactMetricCoordinateGuard G+1)) (compactSourceFactorBasis G)))ᴴ*compactTailDecode G := by
  ext i j
  simp [compactSourceFactorActiveDecode,compactSourceFactorTable,compactMetricCoordinates,compactTailDecode,Matrix.mul_apply,
    Matrix.conjTranspose_apply,gaussianRationalMatrix,gaussianRationalTableMatrix,gaussianRationalEmbed_star]

theorem compact_source_factor_source_numeric_form {r : ℕ} {X : Type} [Fintype X] [_unusedDecidableEqX : DecidableEq X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r) (hG : compactTailDecode G=Qᴴ*Q) (ε : ℚ) :
    compactSourceFactorActiveDecode G (compactSourceFactorTable G ε)=
      (compactMetricApproxFrame Q G (ε/(compactMetricCoordinateGuard G+1)) (compactSourceFactorBasis G))ᴴ*Q := by
  rw [compact_source_factor_source_decode,hG,← Matrix.mul_assoc,← Matrix.conjTranspose_mul,
    compact_eval_metric_coordinates_image]

theorem compact_source_factor_source_norm_guard {r : ℕ} {X : Type} [Fintype X] [_unusedDecidableEqX : DecidableEq X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r) (hG : compactTailDecode G=Qᴴ*Q) :
    ‖Q‖ ≤ ((compactMetricCoordinateGuard G+1 : ℚ) : ℝ) := by
  have hc : (0 : ℝ) ≤ (compactMetricCoordinateGuard G : ℝ) := by
    exact_mod_cast compact_eval_metric_coordinate_guard_nonneg G
  have hb : ‖compactTailDecode G‖ ≤ (compactMetricCoordinateGuard G : ℝ) := by
    apply (compact_eval_rectangular_norm_le_sum _).trans
    have he (i j : Fin r) : ‖compactTailDecode G i j‖ ≤
        ((|G[i][j].re|+|G[i][j].im| : ℚ) : ℝ) := by
      simpa only [compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix,Matrix.map_apply,
        gaussianRationalEmbed_re,gaussianRationalEmbed_im,Rat.cast_add,Rat.cast_abs] using
        Complex.norm_le_abs_re_add_abs_im (gaussianRationalEmbed G[i][j])
    calc
      _ ≤ ∑ i : Fin r, ∑ j : Fin r, ((|G[i][j].re|+|G[i][j].im| : ℚ) : ℝ) := by
        exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he i j))
      _ = _ := by simp [compactMetricCoordinateGuard]
  rw [hG,Matrix.l2_opNorm_conjTranspose_mul_self] at hb
  push_cast
  nlinarith [norm_nonneg Q]

theorem compact_source_factor_source_error {r : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r) (hG : compactTailDecode G=Qᴴ*Q)
    (ε : ℚ) (hε : 0 < ε) :
    ‖compactSourceFactorActiveDecode G (compactSourceFactorTable G ε)-(compactSourceFactorFrame Q G)ᴴ*Q‖ ≤ (ε : ℝ) := by
  let η := ε/(compactMetricCoordinateGuard G+1)
  have hc := compact_eval_metric_coordinate_guard_nonneg G
  have hη : 0 < η := by dsimp [η]; positivity
  have he := compact_eval_approximate_metric_frame_error Q G hG η hη (compactSourceFactorBasis G)
    (compact_metric_gs_run_orthogonal Q G hG _ r)
  rw [compact_source_factor_source_numeric_form Q G hG,← Matrix.sub_mul,← Matrix.conjTranspose_sub]
  apply (Matrix.l2_opNorm_mul _ _).trans
  calc
    _ = ‖compactMetricApproxFrame Q G η (compactSourceFactorBasis G)-compactSourceFactorFrame Q G‖*‖Q‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ (η : ℝ)*((compactMetricCoordinateGuard G+1 : ℚ) : ℝ) :=
      mul_le_mul he (compact_source_factor_source_norm_guard Q G hG) (norm_nonneg _) (by exact_mod_cast hη.le)
    _ = (ε : ℝ) := by
      have hp : ((compactMetricCoordinateGuard G+1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast (by positivity : compactMetricCoordinateGuard G+1 ≠ 0)
      dsimp [η]
      push_cast
      field_simp



noncomputable def compactSourceFactorInclusion {r : ℕ} (G : GaussianRationalTable r) :
    Matrix (Fin r) {i : Fin r // (compactMetricMask G (compactSourceFactorBasis G))[i]=true} ℂ :=
  fun i j => if i=j.val then 1 else 0

theorem compact_source_factor_source_inclusion_isometry {r : ℕ} (G : GaussianRationalTable r) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (compactSourceFactorInclusion G) := by
  ext i j
  simp [compactSourceFactorInclusion,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    Subtype.ext_iff,eq_comm]

theorem compact_source_factor_source_pad_table {r : ℕ} (G : GaussianRationalTable r) (ε : ℚ) :
    compactTailDecode (compactSourceFactorTable G ε)=compactSourceFactorInclusion G*compactSourceFactorActiveDecode G (compactSourceFactorTable G ε) := by
  ext i j
  simp only [compactSourceFactorInclusion,compactSourceFactorActiveDecode,Matrix.mul_apply,ite_mul,one_mul,zero_mul]
  by_cases hi : (compactMetricMask G (compactSourceFactorBasis G))[i]=true
  · have he : (∑ x : {i : Fin r // (compactMetricMask G (compactSourceFactorBasis G))[i]=true},
        if i=x.val then gaussianRationalEmbed (compactSourceFactorTable G ε)[x.val][j] else 0)=
      gaussianRationalEmbed (compactSourceFactorTable G ε)[i][j] := by
      rw [Finset.sum_eq_single (⟨i,hi⟩ : {i : Fin r // (compactMetricMask G (compactSourceFactorBasis G))[i]=true})]
      · simp
      · intro x _ hx
        have hh : i ≠ x.val := by intro hh; exact hx (Subtype.ext hh.symm)
        simp [hh]
      · simp
    exact he.symm
  · have hzero : (compactSourceFactorTable G ε)[i][j]=0 := by
      simp only [Fin.getElem_fin] at hi
      simp [compactSourceFactorTable,compactMetricApproxColumns,hi,Fin.getElem_fin]
    change gaussianRationalEmbed (compactSourceFactorTable G ε)[i][j]=_
    rw [hzero,map_zero]
    symm
    apply Finset.sum_eq_zero
    intro x _
    have hh : i ≠ x.val := by intro hh; subst i; exact hi x.property
    simp [hh]

theorem compact_source_factor_produce {r : ℕ} (G : GaussianRationalTable r) (hG : (compactTailDecode G).PosSemidef)
    : ∃ K : Matrix (Fin r) (Fin r) ℂ,
    Kᴴ*K=compactTailDecode G ∧ ∀ (ε : ℚ), 0 < ε →
      ‖compactTailDecode (compactSourceFactorTable G ε)-K‖ ≤ (ε : ℝ) := by
  obtain ⟨Q,hQ⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.gram_positive_matrix_actual_factorization (Fin r) _ hG
  let L := (compactSourceFactorFrame Q G)ᴴ*Q
  let C := compactSourceFactorInclusion G
  have hC : Cᴴ*C=1 := compact_source_factor_source_inclusion_isometry G
  refine ⟨C*L,?_,?_⟩
  · calc
      (C*L)ᴴ*(C*L) = Lᴴ*(Cᴴ*C)*L := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = Lᴴ*L := by rw [hC,Matrix.mul_one]
      _ = _ := compact_source_factor_source_factor_gram Q G hQ.symm
  · intro ε hε
    rw [compact_source_factor_source_pad_table,← Matrix.mul_sub]
    apply (Matrix.l2_opNorm_mul _ _).trans
    calc
      _ ≤ 1*(ε : ℝ) := mul_le_mul (Qatlib.Concepts.BlockEncoding.Encoding.IsIsometry.norm_le_one (compact_source_factor_source_inclusion_isometry G))
        (compact_source_factor_source_error Q G hQ.symm ε hε) (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _

/-- A source-only rational PSD table supplies a single factor at every accuracy. -/
theorem compact_source_factor : ∀ (r : ℕ) (T : GaussianRationalTable r),
    (compactTailDecode T).PosSemidef →
    ∃ K : Matrix (Fin r) (Fin r) ℂ, Kᴴ*K=compactTailDecode T ∧
      ∀ (ε : ℚ), 0 < ε →
        ‖compactTailDecode (compactSourceFactorTable T ε)-K‖ ≤ (ε : ℝ) := by
  intro r T hT
  exact compact_source_factor_produce T hT

end QuantumAlgorithmResearch.MultivarNorm

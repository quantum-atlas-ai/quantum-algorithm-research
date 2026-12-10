module

public import Qatlib.Papers.PolyTransform26.ResidualCert.CertificateGram
public import QuantumAlgorithmResearch.MultivarNorm.CompactGradeProgramData
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailProgram
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Papers.PolyTransform26.ResidualCert

/-! # Exact rational production of all response grades

The stored program realizes the classical unnormalized Gram--Schmidt process
in the original Gram metric, including singular maps and zero intermediate
columns. Removing the next-tail projection and applying the same program
produces each full response grade. Active columns form an orthogonal basis.
Bit-height, numeric evaluation, primitive charges, and peak machine space
are separate claims and are not asserted here.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

theorem compact_metric_pair_embed {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (u v : CompactMetricVector r) :
    gaussianRationalEmbed (compactMetricPair G u v)=inner ℂ (compactMetricImage Q u) (compactMetricImage Q v) := by
  have hg : gaussianRationalEmbed (compactMetricPair G u v)=
      star (compactTailVector u).ofLp ⬝ᵥ (compactTailDecode G*ᵥ(compactTailVector v).ofLp) := by
    simp [compactMetricPair,compactTailVector,compactTailDecode,gaussianRationalMatrix,
      dotProduct,Matrix.mulVec,gaussianRationalEmbed_star]
  rw [hg,hG,← Matrix.mulVec_mulVec]
  simp only [compactMetricImage,EuclideanSpace.inner_eq_star_dotProduct,Matrix.toLpLin_apply,
    Matrix.star_mulVec,Matrix.dotProduct_mulVec]
  rw [← Matrix.dotProduct_mulVec,dotProduct_comm]

private theorem compact_image_sub_sum {r n : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (v : CompactMetricVector r) (us : Vector (CompactMetricVector r) n)
    (a : Vector GaussianRational n) :
    compactMetricImage Q (Vector.ofFn (fun j : Fin r => v[j.val]-∑ i : Fin n, a[i.val]*us[i.val][j.val])) =
      compactMetricImage Q v-∑ i : Fin n, gaussianRationalEmbed a[i.val] • compactMetricImage Q us[i.val] := by
  have hc : compactTailVector (Vector.ofFn (fun j : Fin r => v[j.val]-∑ i : Fin n, a[i.val]*us[i.val][j.val])) =
      compactTailVector v-∑ i : Fin n, gaussianRationalEmbed a[i.val] • compactTailVector us[i.val] := by
    apply WithLp.ofLp_injective
    ext j
    simp [compactTailVector,WithLp.ofLp_sum]
  unfold compactMetricImage
  rw [hc,map_sub,map_sum]
  simp only [map_smul]

private theorem compact_gs_step {X : Type} [Fintype X] (f : ℕ → EuclideanSpace ℂ X) (n : ℕ) :
    InnerProductSpace.gramSchmidt ℂ f n=f n-∑ i : Fin n,
      (inner ℂ (InnerProductSpace.gramSchmidt ℂ f i) (f n)/
        inner ℂ (InnerProductSpace.gramSchmidt ℂ f i) (InnerProductSpace.gramSchmidt ℂ f i)) •
      InnerProductSpace.gramSchmidt ℂ f i := by
  rw [InnerProductSpace.gramSchmidt_def,Nat.Iio_eq_range,← Fin.sum_univ_eq_sum_range]
  simp only [Submodule.starProjection_singleton,inner_self_eq_norm_sq_to_K,map_pow]

theorem compact_metric_gs_run_image {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (xs : Vector (CompactMetricVector r) c) (n : ℕ) :
    ∀ i : Fin n, compactMetricImage Q (compactMetricOrthogonalRun G xs n)[i]=
      InnerProductSpace.gramSchmidt ℂ
        (fun t => compactMetricImage Q (xs.getD t (Vector.replicate r 0))) i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [compactMetricOrthogonalRun,compactMetricRemove,Fin.getElem_fin,Fin.val_last,Vector.getElem_push_eq]
      rw [compact_image_sub_sum,compact_gs_step]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [Vector.getElem_ofFn,map_div₀,compact_metric_pair_embed Q G hG]
      simp only [Fin.getElem_fin] at ih ⊢
      rw [ih i]
    · simpa only [compactMetricOrthogonalRun,Fin.getElem_fin,Fin.val_castSucc,
        Vector.getElem_push_lt i.isLt] using ih i

private theorem compact_fin_range {E : Type} (f : ℕ → E) (n : ℕ) :
    Set.range (fun i : Fin n => f i)=f '' Set.Iio n := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,i.isLt,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩

theorem compact_metric_gs_run_orthogonal {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (xs : Vector (CompactMetricVector r) c) (n : ℕ) :
    Pairwise (fun i j : Fin n =>
      inner ℂ (compactMetricImage Q (compactMetricOrthogonalRun G xs n)[i]) (compactMetricImage Q (compactMetricOrthogonalRun G xs n)[j])=0) := by
  intro i j hij
  simp_rw [compact_metric_gs_run_image Q G hG]
  exact InnerProductSpace.gramSchmidt_orthogonal ℂ _ (fun h => hij (Fin.ext h))

theorem compact_metric_gs_span {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (xs : Vector (CompactMetricVector r) c) :
    Submodule.span ℂ (Set.range (fun i : Fin c => compactMetricImage Q (compactMetricOrthogonalRun G xs c)[i]))=
    Submodule.span ℂ (Set.range (fun i : Fin c => compactMetricImage Q xs[i])) := by
  have hv (i : Fin c) : xs.getD i (Vector.replicate r 0)=xs[i] := by
    simp [Vector.getD,Array.getD,i.isLt]
  simp_rw [compact_metric_gs_run_image Q G hG]
  rw [compact_fin_range,InnerProductSpace.span_gramSchmidt_Iio,← compact_fin_range]
  simp only [hv]

private theorem compact_orthogonal_projection_sum {E I : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype I]
    (u : I → E) (hu : Pairwise (fun i j => inner ℂ (u i) (u j)=0)) (x : E) :
    (Submodule.span ℂ (Set.range u)).starProjection x=
      ∑ i, (inner ℂ (u i) x / inner ℂ (u i) (u i)) • u i := by
  classical
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  · have hker : Submodule.span ℂ (Set.range u) ≤
        (innerSL ℂ (x-∑ i, (inner ℂ (u i) x/inner ℂ (u i) (u i)) • u i)).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro y ⟨i,rfl⟩
      change inner ℂ (x-∑ j, (inner ℂ (u j) x/inner ℂ (u j) (u j)) • u j) (u i)=0
      apply inner_eq_zero_symm.mp
      rw [inner_sub_right,inner_sum,sub_eq_zero]
      simp only [inner_smul_right]
      rw [Finset.sum_eq_single i]
      · by_cases hi : u i=0
        · simp [hi]
        · rw [div_mul_cancel₀ _ (inner_self_ne_zero.mpr hi)]
      · intro j _ hji
        rw [hu (Ne.symm hji),mul_zero]
      · simp
    intro y hy
    exact hker hy

theorem compact_metric_remove_image {r n : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (us : Vector (CompactMetricVector r) n) (v : CompactMetricVector r) :
    compactMetricImage Q (compactMetricRemove G us v)=compactMetricImage Q v-∑ i : Fin n,
      (inner ℂ (compactMetricImage Q us[i]) (compactMetricImage Q v)/
        inner ℂ (compactMetricImage Q us[i]) (compactMetricImage Q us[i])) • compactMetricImage Q us[i] := by
  unfold compactMetricRemove
  simp only [Fin.getElem_fin]
  rw [compact_image_sub_sum]
  simp only [Vector.getElem_ofFn,map_div₀,compact_metric_pair_embed Q G hG]

theorem compact_metric_remove_projection {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (xs : Vector (CompactMetricVector r) c) (v : CompactMetricVector r) :
    compactMetricImage Q (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)=compactMetricImage Q v-
      (Submodule.span ℂ (Set.range (fun i : Fin c => compactMetricImage Q xs[i]))).starProjection (compactMetricImage Q v) := by
  rw [compact_metric_remove_image Q G hG,
    ← compact_orthogonal_projection_sum _ (compact_metric_gs_run_orthogonal Q G hG xs c),compact_metric_gs_span Q G hG]

private theorem compact_get_ofFn_fin {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f)[i]=f i := by simp [Fin.getElem_fin]

private theorem compact_matrix_range_cols {I O : Type} [Fintype I] [DecidableEq I] [_unusedFintypeO : Fintype O]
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

theorem compact_metric_columns_span {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (M : GaussianRationalTable r) :
    Submodule.span ℂ (Set.range (fun i : Fin r => compactMetricImage Q (compactMetricColumns M)[i]))=
      (Q*compactTailDecode M).toEuclideanLin.range := by
  rw [compact_matrix_range_cols]
  congr 2
  funext i
  apply WithLp.ofLp_injective
  ext x
  simp [compactMetricImage,compactMetricColumns,compactTailVector,Matrix.col,Matrix.mul_apply,Matrix.mulVec,
    dotProduct,compactTailDecode,gaussianRationalMatrix,gaussianRationalTableMatrix]

private theorem compact_nested_grade_map {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U V : Submodule ℂ E) (hle : V ≤ U) :
    U.map (LinearMap.id-V.starProjection.toLinearMap)=U ⊓ Vᗮ := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨U.sub_mem hy (hle (V.orthogonalProjection y).property),V.sub_starProjection_mem_orthogonal y⟩
  · intro hx
    refine ⟨x,hx.1,?_⟩
    change x-V.starProjection x=x
    rw [(V.starProjection_apply_eq_zero_iff).mpr hx.2,sub_zero]

theorem compact_metric_grade_span {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G A B : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q)
    (hle : (Q*compactTailDecode B).toEuclideanLin.range ≤ (Q*compactTailDecode A).toEuclideanLin.range) :
    Submodule.span ℂ (Set.range (fun i : Fin r => compactMetricImage Q (compactMetricGradeCoords G A B)[i]))=
      (Q*compactTailDecode A).toEuclideanLin.range ⊓ (Q*compactTailDecode B).toEuclideanLin.rangeᗮ := by
  unfold compactMetricGradeCoords
  rw [compact_metric_gs_span Q G hG]
  simp only [compact_get_ofFn_fin,compact_metric_remove_projection Q G hG,compact_metric_columns_span]
  let V := (Q*compactTailDecode B).toEuclideanLin.range
  let L := LinearMap.id-V.starProjection.toLinearMap
  have he : (fun i : Fin r => compactMetricImage Q (compactMetricColumns A)[i]-V.starProjection (compactMetricImage Q (compactMetricColumns A)[i]))=
      L ∘ (fun i : Fin r => compactMetricImage Q (compactMetricColumns A)[i]) := rfl
  rw [he,Set.range_comp,← Submodule.map_span,compact_metric_columns_span]
  exact compact_nested_grade_map _ _ hle

theorem compact_metric_grade_orthogonal {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G A B : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) :
    Pairwise (fun i j : Fin r => inner ℂ
      (compactMetricImage Q (compactMetricGradeCoords G A B)[i]) (compactMetricImage Q (compactMetricGradeCoords G A B)[j])=0) :=
  compact_metric_gs_run_orthogonal Q G hG _ r

theorem compact_metric_norm_zero {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (v : CompactMetricVector r) :
    compactMetricPair G v v=0 ↔ compactMetricImage Q v=0 := by
  rw [← gaussianRationalEmbed.injective.eq_iff,map_zero,compact_metric_pair_embed Q G hG,inner_self_eq_zero]

theorem compact_metric_grade_tables_span {k r : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (hn : ∀ w : List (Fin k), w.length=D → matrixWord (fun j : Fin k => compactTailDecode A[j]) w=0)
    (s : Fin D) :
    Submodule.span ℂ (Set.range (fun i : Fin r => compactMetricImage Q (compactGradeTables v A G D)[s][i]))=
      responseGrade (compactResponse Q (compactTailVector v) (fun j : Fin k => compactTailDecode A[j])) s := by
  have h0 := (compact_tail_tables_response_range v A D hn Q s.castSucc).2
  have h1 := (compact_tail_tables_response_range v A D hn Q s.succ).2
  have hle : (Q*compactTailDecode (compactTailTables v A D)[s.succ]).toEuclideanLin.range ≤
      (Q*compactTailDecode (compactTailTables v A D)[s.castSucc]).toEuclideanLin.range := by
    rw [h0,h1]
    exact response_tail_antitone _ (Nat.le_succ s)
  simp only [compactGradeTables,compact_get_ofFn_fin]
  rw [compact_metric_grade_span Q G _ _ hG hle,h0,h1]
  rfl

theorem compact_metric_grade_tables_orthogonal {k r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) (s : Fin D) :
    Pairwise (fun i j : Fin r => inner ℂ
      (compactMetricImage Q (compactGradeTables v A G D)[s][i])
      (compactMetricImage Q (compactGradeTables v A G D)[s][j])=0) := by
  simp only [compactGradeTables,compact_get_ofFn_fin]
  exact compact_metric_grade_orthogonal Q G _ _ hG

theorem compact_metric_mask_correct {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (us : Vector (CompactMetricVector r) c) (i : Fin c) :
    (compactMetricMask G us)[i]=true ↔ compactMetricImage Q us[i] ≠ 0 := by
  simp only [compactMetricMask,compact_get_ofFn_fin,decide_eq_true_eq,ne_eq,compact_metric_norm_zero Q G hG]

theorem compact_metric_active_independent {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (us : Vector (CompactMetricVector r) c)
    (ho : Pairwise (fun i j : Fin c => inner ℂ (compactMetricImage Q us[i]) (compactMetricImage Q us[j])=0)) :
    LinearIndependent ℂ (fun i : {i : Fin c // (compactMetricMask G us)[i]=true} => compactMetricImage Q us[i.val]) := by
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro i
    exact (compact_metric_mask_correct Q G hG us i.val).mp i.property
  · intro i j hij
    exact ho (fun h => hij (Subtype.ext h))

theorem compact_metric_active_span {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r)
    (hG : compactTailDecode G=Qᴴ*Q) (us : Vector (CompactMetricVector r) c) :
    Submodule.span ℂ (Set.range (fun i : {i : Fin c // (compactMetricMask G us)[i]=true} => compactMetricImage Q us[i.val]))=
      Submodule.span ℂ (Set.range (fun i : Fin c => compactMetricImage Q us[i])) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.val,rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    by_cases hi : (compactMetricMask G us)[i]=true
    · exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    · have hz : compactMetricImage Q us[i]=0 := by
        simpa only [compact_metric_mask_correct Q G hG,not_not] using hi
      change compactMetricImage Q us[i] ∈ _
      rw [hz]
      exact Submodule.zero_mem _

/-- Stored original-metric orthogonalization with an exact active-column basis. -/
theorem compact_metric_orthogonalize : ∀ (r c : ℕ) (G : GaussianRationalTable r)
    (xs : Vector (CompactMetricVector r) c) (X : Type) [Fintype X]
    (Q : Matrix X (Fin r) ℂ),
  compactTailDecode G=Qᴴ*Q →
  let us := compactMetricOrthogonalRun G xs c
  (Pairwise (fun i j : Fin c => inner ℂ (compactMetricImage Q us[i]) (compactMetricImage Q us[j])=0)) ∧
  Submodule.span ℂ (Set.range (fun i : Fin c => compactMetricImage Q us[i]))=
    Submodule.span ℂ (Set.range (fun i : Fin c => compactMetricImage Q xs[i])) ∧
  (∀ i : Fin c, (compactMetricMask G us)[i]=true ↔ compactMetricImage Q us[i] ≠ 0) ∧
  LinearIndependent ℂ (fun i : {i : Fin c // (compactMetricMask G us)[i]=true} => compactMetricImage Q us[i.val]) ∧
  Submodule.span ℂ (Set.range (fun i : {i : Fin c // (compactMetricMask G us)[i]=true} => compactMetricImage Q us[i.val]))=
    Submodule.span ℂ (Set.range (fun i : Fin c => compactMetricImage Q xs[i])) := by
  intro r c G xs X _ Q hG
  have ho := compact_metric_gs_run_orthogonal Q G hG xs c
  refine ⟨ho,compact_metric_gs_span Q G hG xs,
    compact_metric_mask_correct Q G hG _,compact_metric_active_independent Q G hG _ ho,?_⟩
  rw [compact_metric_active_span Q G hG,compact_metric_gs_span Q G hG]

/-- Actual rational tail data produce orthogonal bases of every full response grade. -/
theorem compact_grade_tables : ∀ (k r D : ℕ) (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (G : GaussianRationalTable r)
    (X : Type) [Fintype X] [DecidableEq X] (Q : Matrix X (Fin r) ℂ),
  compactTailDecode G=Qᴴ*Q →
  (∀ w : List (Fin k), w.length=D → matrixWord (fun j : Fin k => compactTailDecode A[j]) w=0) →
  ∀ s : Fin D,
  let us := (compactGradeTables v A G D)[s]
  (Pairwise (fun i j : Fin r => inner ℂ (compactMetricImage Q us[i]) (compactMetricImage Q us[j])=0)) ∧
  (∀ i : Fin r, (compactMetricMask G us)[i]=true ↔ compactMetricImage Q us[i] ≠ 0) ∧
  LinearIndependent ℂ (fun i : {i : Fin r // (compactMetricMask G us)[i]=true} => compactMetricImage Q us[i.val]) ∧
  Submodule.span ℂ (Set.range (fun i : {i : Fin r // (compactMetricMask G us)[i]=true} => compactMetricImage Q us[i.val]))=
    responseGrade (compactResponse Q (compactTailVector v) (fun j : Fin k => compactTailDecode A[j])) s := by
  intro k r D v A G X _ _ Q hG hn s
  have ho := compact_metric_grade_tables_orthogonal Q G hG v A D s
  refine ⟨ho,compact_metric_mask_correct Q G hG _,
    compact_metric_active_independent Q G hG _ ho,?_⟩
  rw [compact_metric_active_span Q G hG,compact_metric_grade_tables_span Q G hG v A D hn s]

/-- The metric promise is discharged by the existing factor of the original certificate. -/
theorem compact_source_metric {B M : Type} [Fintype B] [Fintype M]
    [DecidableEq B] [DecidableEq M] {r : ℕ}
    (T : Matrix (B × Fin r) (B × Fin r) GaussianRational)
    (K : Matrix M (B × Fin r) ℂ) (hK : Kᴴ*K=T.map gaussianRationalEmbed) :
    compactTailDecode (compactSourceMetric T)=(certificateStackedFactor K)ᴴ*certificateStackedFactor K := by
  rw [certificate_stacked_identity,hK]
  ext s t
  simp [compactSourceMetric,compactTailDecode,gaussianRationalMatrix,
    gaussianRationalTableMatrix,gaussianRationalTable,certificateGramPullback,
    Matrix.one_apply]

end QuantumAlgorithmResearch.MultivarNorm

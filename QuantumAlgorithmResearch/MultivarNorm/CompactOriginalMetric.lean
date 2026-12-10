module

public import QuantumAlgorithmResearch.MultivarNorm.CompactOriginalMetricData
public import QuantumAlgorithmResearch.MultivarNorm.CompactGradeProgram
public import Qatlib.Concepts.MpsAdaptation.MpsTransfer.GramContraction
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

@[expose] public section

open Qatlib.Concepts.GramQueryCore.GramRealization
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Original-coordinate formulas for every stored metric projection

Zero pivots contribute zero, so active output coordinates and the corresponding
original input columns have the same span before applying Q. The selected original
Gram is positive definite. Injectivity on this selected span upgrades the physical
projection identity to the exact coordinate identity. Actual input prefixes give
one such formula for every stored intermediate column. Determinants and inverses
are proof devices for bit-height bounds, not replacement execution algorithms.
-/

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

-- Closed inverse-Gram formulas are proof devices for bit heights, not the executed inverse algorithm.
private theorem compact_metric_original_inverse_gram_projection {m : ℕ} {I : Type} [Fintype I] [DecidableEq I] (X : Matrix (Fin m) I ℂ)
    (hX : IsUnit (Xᴴ*X).det) (y : EuclideanSpace ℂ (Fin m)) :
    (X*(Xᴴ*X)⁻¹*Xᴴ).toEuclideanLin y=
      X.toEuclideanLin.range.starProjection y := by
  let P := X*(Xᴴ*X)⁻¹*Xᴴ
  have hp : P*X=X := (Qatlib.Concepts.MpsAdaptation.MpsTransfer.gram_full_rank_transfer X X hX (by simpa using (Matrix.PosSemidef.zero : (0 : Matrix I I ℂ).PosSemidef))).2
  have hself : Pᴴ=P := by
    dsimp [P]
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      (Matrix.isHermitian_conjTranspose_mul_self X).inv.eq,Matrix.mul_assoc]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine ⟨((Xᴴ*X)⁻¹*Xᴴ).toEuclideanLin y,?_⟩
    apply WithLp.ofLp_injective
    change X *ᵥ (((Xᴴ*X)⁻¹*Xᴴ) *ᵥ y.ofLp)=P *ᵥ y.ofLp
    rw [Matrix.mulVec_mulVec]
    simp only [P,Matrix.mul_assoc]
  · rintro z ⟨v,rfl⟩
    have hxy : Xᴴ*(1-P)=0 := by
      have hh := congrArg Matrix.conjTranspose hp
      simp only [Matrix.conjTranspose_mul,hself] at hh
      rw [Matrix.mul_sub,Matrix.mul_one,hh,sub_self]
    change inner ℂ (y-P.toEuclideanLin y) (X.toEuclideanLin v)=0
    apply inner_eq_zero_symm.mp
    have hzero : Xᴴ *ᵥ (y-P.toEuclideanLin y).ofLp=0 := by
      change Xᴴ *ᵥ (y.ofLp-P *ᵥ y.ofLp)=0
      rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec]
      have he : Xᴴ*P=Xᴴ := by
        have hh := congrArg Matrix.conjTranspose hp
        simpa only [Matrix.conjTranspose_mul,hself] using hh
      rw [he,sub_self]
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    change (y-P.toEuclideanLin y).ofLp ⬝ᵥ star (X *ᵥ v.ofLp)=0
    rw [Matrix.star_mulVec,dotProduct_comm,← Matrix.dotProduct_mulVec,hzero,dotProduct_zero]










private theorem compact_metric_original_rectangular_range_cols {m : ℕ} {I : Type} [Fintype I] [DecidableEq I] (B : Matrix (Fin m) I ℂ) :
    B.toEuclideanLin.range=Submodule.span ℂ (Set.range (fun i => WithLp.toLp 2 (B.col i))) := by
  have he : B.toEuclideanLin.range=(Matrix.toLin' B).range.map
      (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨Matrix.toLin' B y.ofLp,⟨y.ofLp,rfl⟩,rfl⟩
    · rintro ⟨y,⟨z,rfl⟩,rfl⟩
      exact ⟨WithLp.toLp 2 z,rfl⟩
  rw [he,Matrix.range_toLin',Submodule.map_span,← Set.range_comp]
  rfl


private theorem compact_metric_original_full_column_injective {m : ℕ} {I : Type} [Fintype I] [DecidableEq I] (X : Matrix (Fin m) I ℂ)
    (hX : IsUnit (Xᴴ*X).det) : Function.Injective X.toEuclideanLin := by
  let L := (Xᴴ*X)⁻¹*Xᴴ
  have hLX : L*X=1 := by dsimp [L]; rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hX]
  intro a b hab
  have hh := congrArg (fun y => WithLp.ofLp (L.toEuclideanLin y)) hab
  apply WithLp.ofLp_injective
  change L *ᵥ (X *ᵥ a.ofLp)=L *ᵥ (X *ᵥ b.ofLp) at hh
  simpa only [Matrix.mulVec_mulVec,hLX,Matrix.one_mulVec] using hh


end QuantumAlgorithmResearch.MultivarNorm


namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

private noncomputable def compactOriginalInputSpan {r c : ℕ} (G : GaussianRationalTable r) (xs : Vector (CompactMetricVector r) c) :=
  Submodule.span ℂ (Set.range (fun i : {i : Fin c // (compactMetricMask G (compactMetricOrthogonalRun G xs c))[i]=true} => compactTailVector xs[i.val]))

theorem compact_metric_original_prefix_get {r c n m : ℕ} (G : GaussianRationalTable r)
    (xs : Vector (CompactMetricVector r) c) (h : n ≤ m) (i : Fin n) :
    (compactMetricOrthogonalRun G xs m)[i.castLE h]=(compactMetricOrthogonalRun G xs n)[i] := by
  induction m with
  | zero =>
    have hn : n=0 := by omega
    subst n
    exact Fin.elim0 i
  | succ m ih =>
    by_cases hn : n=m+1
    · subst n; rfl
    · have hh : n ≤ m := by omega
      simp only [compactMetricOrthogonalRun,Fin.getElem_fin,Fin.val_castLE,
        Vector.getElem_push_lt (i.isLt.trans_le hh)]
      exact ih hh

private theorem compact_metric_original_mask_iff {r c : ℕ} (G : GaussianRationalTable r) (us : Vector (CompactMetricVector r) c) (i : Fin c) :
    (compactMetricMask G us)[i]=true ↔ compactMetricPair G us[i] us[i] ≠ 0 := by
  simp [compactMetricMask,Fin.getElem_fin]

private theorem compact_metric_original_remove_coordinate_sum {r n : ℕ} (G : GaussianRationalTable r)
    (us : Vector (CompactMetricVector r) n) (v : CompactMetricVector r) :
    compactTailVector (compactMetricRemove G us v)=compactTailVector v-
      ∑ i : Fin n, gaussianRationalEmbed (compactMetricPair G us[i] v/compactMetricPair G us[i] us[i]) • compactTailVector us[i] := by
  apply WithLp.ofLp_injective
  ext j
  simp [compactMetricRemove,compactTailVector,WithLp.ofLp_sum,Fin.getElem_fin]

private theorem compact_metric_original_active_prefix_span {r c : ℕ} (G : GaussianRationalTable r)
    (xs : Vector (CompactMetricVector r) c) (n : ℕ) (hn : n ≤ c) :
    ∀ i : Fin n, (compactMetricMask G (compactMetricOrthogonalRun G xs c))[i.castLE hn]=true →
      compactTailVector (compactMetricOrthogonalRun G xs n)[i] ∈ compactOriginalInputSpan G xs := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro hi
      have hnc : n < c := by omega
      have hv : xs.getD n (Vector.replicate r 0)=xs[n] := (Array.getElem_eq_getD _).symm
      have hx : compactTailVector xs[(⟨n,hnc⟩ : Fin c)] ∈ compactOriginalInputSpan G xs :=
        Submodule.subset_span ⟨⟨⟨n,hnc⟩,hi⟩,rfl⟩
      simp only [compactMetricOrthogonalRun,Fin.getElem_fin,Fin.val_last,Vector.getElem_push_eq,hv]
      rw [compact_metric_original_remove_coordinate_sum]
      apply Submodule.sub_mem _ hx
      apply Submodule.sum_mem
      intro j _
      by_cases hz : compactMetricPair G (compactMetricOrthogonalRun G xs n)[j] (compactMetricOrthogonalRun G xs n)[j]=0
      · simp only [Fin.getElem_fin] at hz
        simp [hz]
      · apply Submodule.smul_mem
        apply ih (by omega) j
        apply (compact_metric_original_mask_iff G _ _).mpr
        simpa only [compact_metric_original_prefix_get G xs (by omega : n ≤ c) j] using hz
    · intro hi
      simp only [compactMetricOrthogonalRun,Fin.getElem_fin,Fin.val_castSucc,
        Vector.getElem_push_lt i.isLt]
      apply ih (by omega) i
      exact hi



private theorem compact_metric_original_removed_correction_active_span {r c : ℕ} (G : GaussianRationalTable r)
    (xs : Vector (CompactMetricVector r) c) (v : CompactMetricVector r) :
    compactTailVector v-compactTailVector (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v) ∈
      compactOriginalInputSpan G xs := by
  rw [compact_metric_original_remove_coordinate_sum,sub_sub_cancel]
  apply Submodule.sum_mem
  intro i _
  by_cases hz : compactMetricPair G (compactMetricOrthogonalRun G xs c)[i] (compactMetricOrthogonalRun G xs c)[i]=0
  · simp only [Fin.getElem_fin] at hz
    simp [hz]
  · exact Submodule.smul_mem _ _ (compact_metric_original_active_prefix_span G xs c le_rfl i ((compact_metric_original_mask_iff G _ i).mpr hz))

private noncomputable def compactOriginalOutputSpan {r c : ℕ} (G : GaussianRationalTable r) (xs : Vector (CompactMetricVector r) c) :=
  Submodule.span ℂ (Set.range (fun i : {i : Fin c // (compactMetricMask G (compactMetricOrthogonalRun G xs c))[i]=true} =>
    compactTailVector (compactMetricOrthogonalRun G xs c)[i.val]))

private theorem compact_metric_original_active_original_mem_output {r c : ℕ} (G : GaussianRationalTable r)
    (xs : Vector (CompactMetricVector r) c) (i : Fin c)
    (hi : (compactMetricMask G (compactMetricOrthogonalRun G xs c))[i]=true) :
    compactTailVector xs[i] ∈ compactOriginalOutputSpan G xs := by
  have hu : compactTailVector (compactMetricOrthogonalRun G xs c)[i] ∈ compactOriginalOutputSpan G xs :=
    Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have he : (compactMetricOrthogonalRun G xs c)[i]=
      compactMetricRemove G (compactMetricOrthogonalRun G xs i.val) xs[i] := by
    have hp := compact_metric_original_prefix_get G xs (by omega : i.val+1 ≤ c) (Fin.last i.val)
    have hv : xs.getD i.val (Vector.replicate r 0)=xs[i] := (Array.getElem_eq_getD _).symm
    simpa only [compactMetricOrthogonalRun,Fin.getElem_fin,Fin.val_castLE,Fin.val_last,Vector.getElem_push_eq,hv] using hp
  rw [he,compact_metric_original_remove_coordinate_sum] at hu
  have hs : (∑ j : Fin i.val,
      gaussianRationalEmbed (compactMetricPair G (compactMetricOrthogonalRun G xs i.val)[j] xs[i]/
        compactMetricPair G (compactMetricOrthogonalRun G xs i.val)[j] (compactMetricOrthogonalRun G xs i.val)[j]) •
        compactTailVector (compactMetricOrthogonalRun G xs i.val)[j]) ∈ compactOriginalOutputSpan G xs := by
    apply Submodule.sum_mem
    intro j _
    by_cases hz : compactMetricPair G (compactMetricOrthogonalRun G xs i.val)[j] (compactMetricOrthogonalRun G xs i.val)[j]=0
    · simp only [Fin.getElem_fin] at hz
      simp [hz]
    · apply Submodule.smul_mem
      have hj : (compactMetricMask G (compactMetricOrthogonalRun G xs c))[j.castLE (by omega : i.val ≤ c)]=true := by
        apply (compact_metric_original_mask_iff G _ _).mpr
        simpa only [compact_metric_original_prefix_get G xs (by omega : i.val ≤ c) j] using hz
      have hm : compactTailVector (compactMetricOrthogonalRun G xs c)[j.castLE (by omega : i.val ≤ c)] ∈
          compactOriginalOutputSpan G xs := Submodule.subset_span ⟨⟨_,hj⟩,rfl⟩
      simpa only [compact_metric_original_prefix_get G xs (by omega : i.val ≤ c) j] using hm
  have hh := Submodule.add_mem _ hu hs
  simpa only [sub_add_cancel] using hh

theorem compact_metric_original_active_coordinate_span_eq {r c : ℕ} (G : GaussianRationalTable r)
    (xs : Vector (CompactMetricVector r) c) :
    Submodule.span ℂ (Set.range (fun i : CompactMetricActiveOriginal G xs =>
      compactTailVector (compactMetricOrthogonalRun G xs c)[i.val])) =
    Submodule.span ℂ (Set.range (fun i : CompactMetricActiveOriginal G xs =>
      compactTailVector xs[i.val])) := by
  change compactOriginalOutputSpan G xs = compactOriginalInputSpan G xs
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨i,rfl⟩
    exact compact_metric_original_active_prefix_span G xs c le_rfl i.val i.property
  · apply Submodule.span_le.mpr
    rintro y ⟨i,rfl⟩
    exact compact_metric_original_active_original_mem_output G xs i.val i.property



theorem compact_metric_original_active_original_independent {r c m : ℕ} (Q : Matrix (Fin m) (Fin r) ℂ)
    (G : GaussianRationalTable r) (hG : compactTailDecode G=Qᴴ*Q)
    (xs : Vector (CompactMetricVector r) c) :
    LinearIndependent ℂ (fun i : {i : Fin c // (compactMetricMask G (compactMetricOrthogonalRun G xs c))[i]=true} =>
      compactMetricImage Q xs[i.val]) := by
  let us := compactMetricOrthogonalRun G xs c
  have hi := compact_metric_active_independent Q G hG us (compact_metric_gs_run_orthogonal Q G hG xs c)
  have hs : Submodule.span ℂ (Set.range (fun i : {i : Fin c // (compactMetricMask G us)[i]=true} =>
      compactMetricImage Q us[i.val]))=
      Submodule.span ℂ (Set.range (fun i : {i : Fin c // (compactMetricMask G us)[i]=true} =>
        compactMetricImage Q xs[i.val])) := by
    have he := congrArg (fun S : Submodule ℂ (EuclideanSpace ℂ (Fin r)) => S.map Q.toEuclideanLin)
      (compact_metric_original_active_coordinate_span_eq G xs)
    simpa only [Submodule.map_span,← Set.range_comp,Function.comp_def,compactMetricImage] using he
  apply (linearIndependent_iff_card_eq_finrank_span).mpr
  change Fintype.card _=Module.finrank ℂ (Submodule.span ℂ (Set.range _))
  rw [← hs]
  exact (finrank_span_eq_card hi).symm

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder



private theorem compact_metric_original_selected_range {r c : ℕ} (G : GaussianRationalTable r) (xs : Vector (CompactMetricVector r) c) :
    (compactMetricSelectedColumns G xs).toEuclideanLin.range=compactOriginalInputSpan G xs := by
  rw [compact_metric_original_rectangular_range_cols]
  rfl

theorem compact_metric_original_selected_gram {r c m : ℕ} (Q : Matrix (Fin m) (Fin r) ℂ)
    (G : GaussianRationalTable r) (hG : compactTailDecode G=Qᴴ*Q)
    (xs : Vector (CompactMetricVector r) c) :
    IsUnit ((Q*compactMetricSelectedColumns G xs)ᴴ*(Q*compactMetricSelectedColumns G xs)).det := by
  have hi := compact_metric_original_active_original_independent Q G hG xs
  have he : Matrix.gram ℂ (fun i : CompactMetricActiveOriginal G xs => compactMetricImage Q xs[i.val])=
      (Q*compactMetricSelectedColumns G xs)ᴴ*(Q*compactMetricSelectedColumns G xs) := by
    ext i j
    change inner ℂ (WithLp.toLp 2 ((Q*compactMetricSelectedColumns G xs).col i))
      (WithLp.toLp 2 ((Q*compactMetricSelectedColumns G xs).col j))=_
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm]
  apply isUnit_iff_ne_zero.mpr
  rw [← he]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hi

private theorem compact_metric_original_selected_images_span {r c m : ℕ} (Q : Matrix (Fin m) (Fin r) ℂ)
    (G : GaussianRationalTable r) (hG : compactTailDecode G=Qᴴ*Q)
    (xs : Vector (CompactMetricVector r) c) :
    Submodule.span ℂ (Set.range (fun i : Fin c => compactMetricImage Q xs[i]))=
      (Q*compactMetricSelectedColumns G xs).toEuclideanLin.range := by
  have hs := compact_metric_active_span Q G hG (compactMetricOrthogonalRun G xs c)
  rw [compact_metric_gs_span Q G hG] at hs
  have he := congrArg (fun S : Submodule ℂ (EuclideanSpace ℂ (Fin r)) => S.map Q.toEuclideanLin)
    (compact_metric_original_active_coordinate_span_eq G xs)
  simp only [Submodule.map_span,← Set.range_comp,Function.comp_def] at he
  change Submodule.span ℂ (Set.range (fun i : CompactMetricActiveOriginal G xs => compactMetricImage Q (compactMetricOrthogonalRun G xs c)[i.val]))=
    Submodule.span ℂ (Set.range (fun i : CompactMetricActiveOriginal G xs => compactMetricImage Q xs[i.val])) at he
  rw [← hs,he,compact_metric_original_rectangular_range_cols]
  rfl

private theorem compact_metric_original_all_rank_coordinate_remove {r c m : ℕ} (Q : Matrix (Fin m) (Fin r) ℂ)
    (G : GaussianRationalTable r) (hG : compactTailDecode G=Qᴴ*Q)
    (xs : Vector (CompactMetricVector r) c) (v : CompactMetricVector r) :
    let B := compactMetricSelectedColumns G xs
    let X := Q*B
    compactTailVector (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)=
      compactTailVector v-B.toEuclideanLin (((Xᴴ*X)⁻¹*Xᴴ).toEuclideanLin (compactMetricImage Q v)) := by
  let B := compactMetricSelectedColumns G xs
  let X := Q*B
  let a := ((Xᴴ*X)⁻¹*Xᴴ).toEuclideanLin (compactMetricImage Q v)
  have hX := compact_metric_original_selected_gram Q G hG xs
  have hmem := compact_metric_original_removed_correction_active_span G xs v
  rw [← compact_metric_original_selected_range G xs] at hmem
  obtain ⟨z,hz⟩ := hmem
  have himg : X.toEuclideanLin z=X.toEuclideanLin a := by
    have hh := compact_metric_remove_projection Q G hG xs v
    rw [compact_metric_original_selected_images_span Q G hG,← compact_metric_original_inverse_gram_projection _ hX] at hh
    have he := congrArg (fun y => Q.toEuclideanLin y) hz
    rw [map_sub] at he
    have hmul : X.toEuclideanLin z=Q.toEuclideanLin (B.toEuclideanLin z) := by
      apply WithLp.ofLp_injective
      change (Q*B) *ᵥ z.ofLp=Q *ᵥ (B *ᵥ z.ofLp)
      rw [Matrix.mulVec_mulVec]
    rw [← hmul] at he
    change X.toEuclideanLin z=compactMetricImage Q v-
      compactMetricImage Q (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v) at he
    rw [hh,sub_sub_cancel] at he
    rw [he]
    apply WithLp.ofLp_injective
    change ((X*(Xᴴ*X)⁻¹*Xᴴ) *ᵥ (compactMetricImage Q v).ofLp)=
      X *ᵥ (((Xᴴ*X)⁻¹*Xᴴ) *ᵥ (compactMetricImage Q v).ofLp)
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have hza : z=a := compact_metric_original_full_column_injective X hX himg
  rw [hza] at hz
  change _=compactTailVector v-B.toEuclideanLin a
  rw [hz]
  abel

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder


theorem compact_metric_original_prefix_run {r c n : ℕ} (G : GaussianRationalTable r)
    (xs : Vector (CompactMetricVector r) c) (hn : n ≤ c) (t : ℕ) (ht : t ≤ n) :
    compactMetricOrthogonalRun G (compactMetricInputPrefix xs n hn) t=compactMetricOrthogonalRun G xs t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have htn : t < n := by omega
    have htc : t < c := by omega
    simp only [compactMetricOrthogonalRun,ih (by omega)]
    have h1 : (compactMetricInputPrefix xs n hn).getD t (Vector.replicate r 0)=(compactMetricInputPrefix xs n hn)[t] :=
      (Array.getElem_eq_getD _).symm
    have h2 : xs.getD t (Vector.replicate r 0)=xs[t] := (Array.getElem_eq_getD _).symm
    rw [h1,h2]
    simp [compactMetricInputPrefix,Fin.getElem_fin]

private theorem compact_metric_original_actual_column {r c : ℕ} (G : GaussianRationalTable r)
    (xs : Vector (CompactMetricVector r) c) (i : Fin c) :
    (compactMetricOrthogonalRun G xs c)[i]=
      compactMetricRemove G (compactMetricOrthogonalRun G (compactMetricInputPrefix xs i.val (by omega)) i.val) xs[i] := by
  have hp := compact_metric_original_prefix_get G xs (by omega : i.val+1 ≤ c) (Fin.last i.val)
  have hv : xs.getD i.val (Vector.replicate r 0)=xs[i] := (Array.getElem_eq_getD _).symm
  simpa only [compact_metric_original_prefix_run G xs (by omega : i.val ≤ c) i.val le_rfl,compactMetricOrthogonalRun,
    Fin.getElem_fin,Fin.val_castLE,Fin.val_last,Vector.getElem_push_eq,hv] using hp


private theorem compact_metric_original_original_metric_formula {r c m : ℕ} (Q : Matrix (Fin m) (Fin r) ℂ)
    (G : GaussianRationalTable r) (hG : compactTailDecode G=Qᴴ*Q)
    (xs : Vector (CompactMetricVector r) c) (v : CompactMetricVector r) :
    let B := compactMetricSelectedColumns G xs
    compactTailVector (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)=
      compactTailVector v-(B*(Bᴴ*compactTailDecode G*B)⁻¹*Bᴴ*compactTailDecode G).toEuclideanLin (compactTailVector v) := by
  rw [compact_metric_original_all_rank_coordinate_remove Q G hG]
  congr 1
  let B := compactMetricSelectedColumns G xs
  have hg : (Q*B)ᴴ*(Q*B)=Bᴴ*compactTailDecode G*B := by
    rw [hG]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  apply WithLp.ofLp_injective
  change B *ᵥ ((((Q*B)ᴴ*(Q*B))⁻¹*(Q*B)ᴴ) *ᵥ (Q *ᵥ (compactTailVector v).ofLp))=
    (B*(Bᴴ*compactTailDecode G*B)⁻¹*Bᴴ*compactTailDecode G) *ᵥ (compactTailVector v).ofLp
  rw [hg]
  simp only [Matrix.mulVec_mulVec,Matrix.conjTranspose_mul,hG,Matrix.mul_assoc]

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem compact_metric_selected_gram_posDef {r c : ℕ} (G : GaussianRationalTable r)
    (hG : (compactTailDecode G).PosSemidef) (xs : Vector (CompactMetricVector r) c) :
    let B := compactMetricSelectedColumns G xs
    (Bᴴ*compactTailDecode G*B).PosDef := by
  obtain ⟨Q,hQ⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.gram_positive_matrix_actual_factorization (Fin r) _ hG
  have hp := hG.conjTranspose_mul_mul_same (compactMetricSelectedColumns G xs)
  apply hp.posDef_iff_det_ne_zero.mpr
  apply isUnit_iff_ne_zero.mp
  have hh := compact_metric_original_selected_gram Q G hQ.symm xs
  simpa only [Matrix.conjTranspose_mul,← hQ,Matrix.mul_assoc] using hh

theorem compact_metric_original_projection {r c : ℕ} (G : GaussianRationalTable r)
    (hG : (compactTailDecode G).PosSemidef)
    (xs : Vector (CompactMetricVector r) c) (v : CompactMetricVector r) :
    let B := compactMetricSelectedColumns G xs
    compactTailVector (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)=
      compactTailVector v-(B*(Bᴴ*compactTailDecode G*B)⁻¹*Bᴴ*compactTailDecode G).toEuclideanLin (compactTailVector v) := by
  obtain ⟨Q,hQ⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.gram_positive_matrix_actual_factorization (Fin r) _ hG
  exact compact_metric_original_original_metric_formula Q G hQ.symm xs v

theorem compact_metric_original_column {r c : ℕ} (G : GaussianRationalTable r)
    (hG : (compactTailDecode G).PosSemidef)
    (xs : Vector (CompactMetricVector r) c) (i : Fin c) :
    let ps := compactMetricInputPrefix xs i.val (by omega)
    let B := compactMetricSelectedColumns G ps
    compactTailVector (compactMetricOrthogonalRun G xs c)[i]=
      compactTailVector xs[i]-(B*(Bᴴ*compactTailDecode G*B)⁻¹*Bᴴ*compactTailDecode G).toEuclideanLin (compactTailVector xs[i]) := by
  rw [compact_metric_original_actual_column G xs i]
  exact compact_metric_original_projection G hG _ _

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

/-- The actual recurrence and every stored column have original-input inverse-Gram formulas, even for singular metrics. -/
theorem compact_metric_original_coordinates : ∀ (r c : ℕ) (G : GaussianRationalTable r) (xs : Vector (CompactMetricVector r) c),
  (compactTailDecode G).PosSemidef →
  let B := compactMetricSelectedColumns G xs
  (Bᴴ*compactTailDecode G*B).PosDef ∧
  (∀ v : CompactMetricVector r,
    compactTailVector (compactMetricRemove G (compactMetricOrthogonalRun G xs c) v)=
      compactTailVector v-(B*(Bᴴ*compactTailDecode G*B)⁻¹*Bᴴ*compactTailDecode G).toEuclideanLin (compactTailVector v)) ∧
  (∀ i : Fin c,
    let ps := compactMetricInputPrefix xs i.val (Nat.le_of_lt i.isLt)
    let C := compactMetricSelectedColumns G ps
    compactTailVector (compactMetricOrthogonalRun G xs c)[i]=
      compactTailVector xs[i]-(C*(Cᴴ*compactTailDecode G*C)⁻¹*Cᴴ*compactTailDecode G).toEuclideanLin (compactTailVector xs[i])) := by
  intro r c G xs hG
  exact ⟨compact_metric_selected_gram_posDef G hG xs,compact_metric_original_projection G hG xs,
    compact_metric_original_column G hG xs⟩

end QuantumAlgorithmResearch.MultivarNorm

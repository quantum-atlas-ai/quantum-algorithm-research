import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingNormSummation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-!
# A weighted matching bound for finite projector families

The norm throughout is the operator norm on the complex Euclidean space.
The projector hypotheses are explicit: adjacent projectors have a quarter
sandwich, and distinct nonadjacent projectors commute. The independent-set
weight bound is used by induction on the finite projector index set.
-/

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open scoped InnerProductSpace
open Matrix

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.WeightedProjectorMatchingBound

noncomputable section

noncomputable local instance matrixCStar {I : Type*} [Fintype I] [DecidableEq I] :
    CStarAlgebra (Matrix I I ℂ) where

/-- A PSD matrix has a Euclidean unit eigenvector at its operator norm. -/
theorem exists_unit_top_eigenvector
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    ∃ ψ : EuclideanSpace ℂ I,
      ‖ψ‖ = 1 ∧
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A ψ = (‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A‖ : ℂ) • ψ := by
  have hs : ‖A‖ ∈ spectrum ℝ A :=
    CStarAlgebra.norm_mem_spectrum_of_nonneg A hA.nonneg
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hs
  obtain ⟨j, hj⟩ := hs
  refine ⟨hA.isHermitian.eigenvectorBasis j,
    hA.isHermitian.eigenvectorBasis.norm_eq_one j, ?_⟩
  apply (WithLp.equiv 2 (I → ℂ)).injective
  change A *ᵥ ⇑(hA.isHermitian.eigenvectorBasis j) =
    (‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A‖ : ℂ) • ⇑(hA.isHermitian.eigenvectorBasis j)
  rw [hA.isHermitian.mulVec_eigenvectorBasis, Matrix.l2_opNorm_toEuclideanCLM,
    ← hj, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

private theorem euclidean_apply_norm_sq
    {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (ψ : EuclideanSpace ℂ I) :
    ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A ψ‖ ^ 2 =
      Complex.re ⟪ψ, Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (Aᴴ * A) ψ⟫_ℂ := by
  rw [map_mul, ← Matrix.star_eq_conjTranspose, map_star]
  exact (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A).apply_norm_sq_eq_inner_adjoint_right ψ

/-- The quarter-sandwich identity gives the exact adjacent projection norm. -/
theorem adjacent_projection_norm
    {I : Type*} [Fintype I] [DecidableEq I]
    {P Q : Matrix I I ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hQPQ : Q * P * Q = (1 / 4 : ℂ) • Q)
    (ψ : EuclideanSpace ℂ I) :
    ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) P (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) Q ψ)‖ =
      (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) Q ψ‖ := by
  have halg : (P * Q)ᴴ * (P * Q) = (1 / 4 : ℂ) • Q := by
    calc
      (P * Q)ᴴ * (P * Q) = Q * (P * P) * Q := by
        rw [Matrix.conjTranspose_mul, hQ.eq, hP.eq]
        simp only [Matrix.mul_assoc]
      _ = (1 / 4 : ℂ) • Q := by rw [hPP, hQPQ]
  have hqalg : Qᴴ * Q = Q := by rw [hQ.eq, hQQ]
  have hs := euclidean_apply_norm_sq (P * Q) ψ
  have hq := euclidean_apply_norm_sq Q ψ
  rw [halg, map_smul] at hs
  rw [hqalg] at hq
  simp only [_root_.smul_apply, inner_smul_right] at hs
  norm_num [Complex.mul_re] at hs
  rw [← hq] at hs
  apply (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (by norm_num) (norm_nonneg _))).mp
  nlinarith [hs]

private theorem sum_self_far_near
    {E G : Type*} [DecidableEq E] [AddCommMonoid G]
    (F : Finset E) (Adj : E → E → Prop) [DecidableRel Adj]
    (hirr : ∀ e, ¬ Adj e e) (g : E → G) (e : E) (he : e ∈ F) :
    (∑ f ∈ F, g f) = g e +
      (∑ f ∈ F.filter (fun f => f ≠ e ∧ ¬ Adj e f), g f) +
      (∑ f ∈ F.filter (fun f => Adj e f), g f) := by
  have hterm : ∀ f : E, g f =
      (if f = e then g f else 0) +
        (if f ≠ e ∧ ¬ Adj e f then g f else 0) +
        (if Adj e f then g f else 0) := by
    intro f
    by_cases hfe : f = e
    · subst f
      simp [hirr e]
    · by_cases hadj : Adj e f <;> simp [hfe, hadj]
  calc
    (∑ f ∈ F, g f) = ∑ f ∈ F,
        ((if f = e then g f else 0) +
          (if f ≠ e ∧ ¬ Adj e f then g f else 0) +
          (if Adj e f then g f else 0)) := Finset.sum_congr rfl fun f _ => hterm f
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left he,
        ← Finset.sum_filter]

private theorem norm_bound_of_decomposition
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (g r n : X) (eigenvalue selfWeight R S : ℝ)
    (hlambda : 0 ≤ eigenvalue) (hw : 0 ≤ selfWeight)
    (hvec : (eigenvalue : ℂ) • g = (selfWeight : ℂ) • g + r + n)
    (hr : ‖r‖ ≤ R * ‖g‖) (hn : ‖n‖ ≤ S) :
    eigenvalue * ‖g‖ ≤ (selfWeight + R) * ‖g‖ + S := by
  calc
    eigenvalue * ‖g‖ = ‖(eigenvalue : ℂ) • g‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlambda]
    _ = ‖(selfWeight : ℂ) • g + r + n‖ := congrArg norm hvec
    _ ≤ ‖(selfWeight : ℂ) • g‖ + ‖r‖ + ‖n‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖(selfWeight : ℂ) • g‖ + R * ‖g‖ + S :=
      add_le_add (add_le_add le_rfl hr) hn
    _ = _ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      ring

private theorem local_projector_inequality
    {E I : Type*} [DecidableEq E] [Fintype I] [DecidableEq I]
    (F : Finset E) (Adj : E → E → Prop) [DecidableRel Adj]
    (hsymm : ∀ ⦃e f : E⦄, Adj e f → Adj f e) (hirr : ∀ e, ¬ Adj e e)
    (P : E → Matrix I I ℂ)
    (hpsd : ∀ e ∈ F, (P e).PosSemidef)
    (hidem : ∀ e ∈ F, P e * P e = P e)
    (hnear : ∀ e ∈ F, ∀ f ∈ F, Adj e f →
      P e * P f * P e = (1 / 4 : ℂ) • P e)
    (hfar : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ¬ Adj e f →
      P e * P f = P f * P e)
    (w : E → ℝ) (hw : ∀ e ∈ F, 0 ≤ w e)
    (ψ : EuclideanSpace ℂ I) (eigenvalue : ℝ) (hlambda : 0 ≤ eigenvalue)
    (heigen : Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
      (∑ f ∈ F, (w f : ℂ) • P f) ψ = (eigenvalue : ℂ) • ψ)
    (e : E) (he : e ∈ F) (R : ℝ)
    (hresidual : ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
      (∑ f ∈ F.filter (fun f => f ≠ e ∧ ¬ Adj e f), (w f : ℂ) • P f)‖ ≤ R) :
    eigenvalue * ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (P e) ψ‖ ≤
      (w e + R) * ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (P e) ψ‖ +
        (1 / 2 : ℝ) * ∑ f ∈ F.filter (fun f => Adj e f),
          w f * ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (P f) ψ‖ := by
  let T := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
  let H := ∑ f ∈ F, (w f : ℂ) • P f
  let D := F.filter (fun f => f ≠ e ∧ ¬ Adj e f)
  let N := F.filter (fun f => Adj e f)
  let HD := ∑ f ∈ D, (w f : ℂ) • P f
  change T H ψ = (eigenvalue : ℂ) • ψ at heigen
  change ‖T HD‖ ≤ R at hresidual
  have hDcomm : (∑ f ∈ D, (w f : ℂ) • (P e * P f)) = HD * P e := by
    simp only [HD, Matrix.sum_mul, Matrix.smul_mul]
    apply Finset.sum_congr rfl
    intro f hf
    have hf' := Finset.mem_filter.mp hf
    rw [hfar e he f hf'.1 hf'.2.1.symm hf'.2.2]
  have hsplit : P e * H = (w e : ℂ) • P e + HD * P e +
      ∑ f ∈ N, (w f : ℂ) • (P e * P f) := by
    calc
      P e * H = ∑ f ∈ F, (w f : ℂ) • (P e * P f) := by
        simp only [H, Matrix.mul_sum, Matrix.mul_smul]
      _ = (w e : ℂ) • (P e * P e) +
          (∑ f ∈ D, (w f : ℂ) • (P e * P f)) +
          ∑ f ∈ N, (w f : ℂ) • (P e * P f) :=
        sum_self_far_near F Adj hirr (fun f => (w f : ℂ) • (P e * P f)) e he
      _ = _ := by rw [hidem e he, hDcomm]
  have hvec : (eigenvalue : ℂ) • (T (P e) ψ) =
      (w e : ℂ) • (T (P e) ψ) + T HD (T (P e) ψ) +
        ∑ f ∈ N, (w f : ℂ) • (T (P e) (T (P f) ψ)) := by
    calc
      (eigenvalue : ℂ) • (T (P e) ψ) = T (P e) (T H ψ) := by
        rw [heigen, map_smul]
      _ = T (P e * H) ψ := by rw [map_mul, mul_apply_eq_comp]
      _ = _ := by
        rw [hsplit]
        simp only [map_add, map_mul, map_smul, map_sum,
          _root_.add_apply, mul_apply_eq_comp,
          _root_.smul_apply, _root_.sum_apply]
  have hNnorm : ‖∑ f ∈ N, (w f : ℂ) • (T (P e) (T (P f) ψ))‖ ≤
      (1 / 2 : ℝ) * ∑ f ∈ N, w f * ‖T (P f) ψ‖ := by
    calc
      ‖∑ f ∈ N, (w f : ℂ) • (T (P e) (T (P f) ψ))‖ ≤
          ∑ f ∈ N, ‖(w f : ℂ) • (T (P e) (T (P f) ψ))‖ := norm_sum_le _ _
      _ = ∑ f ∈ N, (1 / 2 : ℝ) * (w f * ‖T (P f) ψ‖) := by
        apply Finset.sum_congr rfl
        intro f hf
        have hf' := Finset.mem_filter.mp hf
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw f hf'.1)]
        have hn := adjacent_projection_norm (hpsd e he).isHermitian
          (hpsd f hf'.1).isHermitian (hidem e he) (hidem f hf'.1)
          (hnear f hf'.1 e he (hsymm hf'.2)) ψ
        change w f * ‖T (P e) (T (P f) ψ)‖ = _
        rw [hn]
        ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hDnorm : ‖T HD (T (P e) ψ)‖ ≤ R * ‖T (P e) ψ‖ :=
    ((T HD).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hresidual (norm_nonneg _))
  change eigenvalue * ‖T (P e) ψ‖ ≤
    (w e + R) * ‖T (P e) ψ‖ + (1 / 2 : ℝ) * ∑ f ∈ N, w f * ‖T (P f) ψ‖
  exact norm_bound_of_decomposition (T (P e) ψ) (T HD (T (P e) ψ))
    (∑ f ∈ N, (w f : ℂ) • (T (P e) (T (P f) ψ))) eigenvalue (w e) R
    ((1 / 2 : ℝ) * ∑ f ∈ N, w f * ‖T (P f) ψ‖)
    hlambda (hw e he) hvec hDnorm hNnorm

/-- The Euclidean operator norm of a nonnegative weighted projector family is
bounded by half the total weight plus half any upper bound on independent-set
weights. The empty independent set is included in `hB`. -/
theorem weighted_projector_matching_norm_bound
    {E I : Type*} [DecidableEq E] [Fintype I] [DecidableEq I] [Nonempty I]
    (F : Finset E) (Adj : E → E → Prop) [DecidableRel Adj]
    (hsymm : ∀ ⦃e f : E⦄, Adj e f → Adj f e) (hirr : ∀ e, ¬ Adj e e)
    (P : E → Matrix I I ℂ)
    (hpsd : ∀ e ∈ F, (P e).PosSemidef)
    (hidem : ∀ e ∈ F, P e * P e = P e)
    (hnear : ∀ e ∈ F, ∀ f ∈ F, Adj e f →
      P e * P f * P e = (1 / 4 : ℂ) • P e)
    (hfar : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ¬ Adj e f →
      P e * P f = P f * P e)
    (w : E → ℝ) (hw : ∀ e ∈ F, 0 ≤ w e) (B : ℝ)
    (hB : ∀ M : Finset E, M ⊆ F →
      (↑M : Set E).Pairwise (fun e f => ¬ Adj e f) → (∑ e ∈ M, w e) ≤ B) :
    ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
      (∑ e ∈ F, (w e : ℂ) • P e)‖ ≤ ((∑ e ∈ F, w e) + B) / 2 := by
  classical
  revert hpsd hidem hnear hfar hw B hB
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro hpsd hidem hnear hfar hw B hB
    have hB0 : 0 ≤ B := by
      simpa using hB ∅ (Finset.empty_subset F) (by simp)
    have hW0 : 0 ≤ ∑ e ∈ F, w e := Finset.sum_nonneg hw
    let T := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
    let H := ∑ e ∈ F, (w e : ℂ) • P e
    have hHpsd : H.PosSemidef := by
      apply Matrix.posSemidef_sum
      intro e he
      exact (hpsd e he).smul (by
        simpa only [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im,
          and_true] using hw e he)
    change ‖T H‖ ≤ ((∑ e ∈ F, w e) + B) / 2
    by_cases hzero : ‖T H‖ = 0
    · rw [hzero]
      positivity
    have hlambda : 0 < ‖T H‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    obtain ⟨ψ, hψ, heigen⟩ := exists_unit_top_eigenvector hHpsd
    change T H ψ = (‖T H‖ : ℂ) • ψ at heigen
    have hact : T H ψ = ∑ e ∈ F, (w e : ℂ) • (T (P e) ψ) := by
      simp only [H, map_sum, map_smul, _root_.sum_apply,
        _root_.smul_apply]
    have hnorm : ‖T H ψ‖ = ‖T H‖ := by
      rw [heigen, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), hψ, mul_one]
    have hpositive : 0 < ∑ e ∈ F, w e * ‖T (P e) ψ‖ := by
      calc
        0 < ‖T H ψ‖ := hnorm.symm ▸ hlambda
        _ = ‖∑ e ∈ F, (w e : ℂ) • (T (P e) ψ)‖ := congrArg norm hact
        _ ≤ ∑ e ∈ F, ‖(w e : ℂ) • (T (P e) ψ)‖ := norm_sum_le _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro e he
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw e he)]
    have hlocal : ∀ e ∈ F,
        ‖T H‖ * ‖T (P e) ψ‖ ≤
          (w e + ((∑ f ∈ F.filter (fun f => f ≠ e ∧ ¬ Adj e f), w f) + B - w e) / 2) *
            ‖T (P e) ψ‖ +
          (1 / 2 : ℝ) * ∑ f ∈ F.filter (fun f => Adj e f), w f * ‖T (P f) ψ‖ := by
      intro e he
      let D := F.filter (fun f => f ≠ e ∧ ¬ Adj e f)
      have hDsub : D ⊆ F := Finset.filter_subset _ _
      have heD : e ∉ D := by simp [D]
      have hDlt : D ⊂ F :=
        (Finset.ssubset_iff_of_subset hDsub).mpr ⟨e, he, heD⟩
      have hDB : ∀ M : Finset E, M ⊆ D →
          (↑M : Set E).Pairwise (fun f g => ¬ Adj f g) →
          (∑ f ∈ M, w f) ≤ B - w e := by
        intro M hM hind
        have hem : e ∉ M := fun hem => heD (hM hem)
        have hinsert : (↑(insert e M) : Set E).Pairwise (fun f g => ¬ Adj f g) := by
          rw [Finset.coe_insert]
          apply hind.insert
          intro f hf _hef
          have hfarf := (Finset.mem_filter.mp (hM hf)).2.2
          exact ⟨hfarf, fun hfe => hfarf (hsymm hfe)⟩
        have hb := hB (insert e M)
          (Finset.insert_subset he (fun f hf => hDsub (hM hf))) hinsert
        rw [Finset.sum_insert hem] at hb
        linarith
      have hIH := ih D hDlt
        (fun f hf => hpsd f (hDsub hf))
        (fun f hf => hidem f (hDsub hf))
        (fun f hf g hg hfg => hnear f (hDsub hf) g (hDsub hg) hfg)
        (fun f hf g hg hfg hnot => hfar f (hDsub hf) g (hDsub hg) hfg hnot)
        (fun f hf => hw f (hDsub hf)) (B - w e) hDB
      have hresidual : ‖T (∑ f ∈ D, (w f : ℂ) • P f)‖ ≤
          ((∑ f ∈ D, w f) + B - w e) / 2 := by
        simpa only [sub_eq_add_neg, add_assoc] using hIH
      exact local_projector_inequality F Adj hsymm hirr P hpsd hidem hnear hfar w hw
        ψ ‖T H‖ hlambda.le heigen e he (((∑ f ∈ D, w f) + B - w e) / 2) hresidual
    have hsum (g : E → ℝ) : (∑ e : F, g e) = ∑ e ∈ F, g e :=
      (Finset.sum_subtype F (fun _ => Iff.rfl) g).symm
    have hdisjoint (e : F) :
        MatchingNormSummation.disjointWeight (fun f g : F => Adj f g)
          (fun f : F => w f) e =
        ∑ f ∈ F.filter (fun f => f ≠ (e : E) ∧ ¬ Adj e f), w f := by
      simp only [MatchingNormSummation.disjointWeight, ne_eq, Subtype.ext_iff,
        Finset.sum_filter]
      exact hsum
        (fun f : E => if f ≠ (e : E) ∧ ¬ Adj e f then w f else 0)
    have hbound := MatchingNormSummation.bound_of_weighted_local_inequalities
      (fun e f : F => Adj e f) (fun _ _ h => hsymm h) (fun e => hirr e)
      (fun e : F => w e) (fun e : F => ‖T (P e) ψ‖)
      (fun e : F => hw e e.property) ‖T H‖ B
      (fun e => by
        rw [hdisjoint e]
        rw [hsum (fun f : E =>
          if Adj e f then w f * ‖T (P f) ψ‖ else 0)]
        simpa only [Finset.sum_filter] using hlocal e e.property)
      (by
        rw [hsum (fun e : E => w e * ‖T (P e) ψ‖)]
        exact hpositive)
    rw [hsum w] at hbound
    exact hbound

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.WeightedProjectorMatchingBound

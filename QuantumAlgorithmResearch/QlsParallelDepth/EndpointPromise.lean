module

public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointSparse
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Field.GeomSum

/-!

The same truncated permutation history used for endpoint readout has
the operator and exact digital promises of the sparse QLS input.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.EndpointPromise

open EndpointHistory EndpointSparse

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem pred_of_successor {T : ℕ} (π : ℕ → Equiv.Perm I) (i : Fin T × I)
    (h : i.1.val + 1 < T) : predecessor π (successor π i h) = i := by
  rcases i with ⟨j, a⟩
  apply Prod.ext
  · apply Fin.ext
    simp [predecessor, successor]
  · simp [predecessor, successor]

omit [Fintype I] [DecidableEq I] in
private theorem successor_of_pred {T : ℕ} (π : ℕ → Equiv.Perm I) (i j : Fin T × I)
    (hj : 0 < j.1.val) (h : predecessor π j = i) :
    ∃ hi : i.1.val + 1 < T, j = successor π i hi :=
  (successor_relation π i j).1 ⟨hj, h.symm⟩

/-- The Gram matrix of the truncated shift is precisely the diagonal
mask of clock addresses with an available successor. -/
theorem shift_gram (T : ℕ) (π : ℕ → Equiv.Perm I) :
    (shift T π)ᴴ * shift T π = diagonal (fun i => if i.1.val + 1 < T then (1 : ℂ) else 0) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.1.val + 1 < T
  · let row := successor π i hi
    rw [Fintype.sum_eq_single row]
    · have hclock : 0 < row.1.val := by
        change 0 < i.1.val + 1
        omega
      have hp : predecessor π row = i := pred_of_successor π i hi
      simp [shift, Matrix.conjTranspose_apply, hclock, hp, hi, Matrix.diagonal_apply, eq_comm]
    · intro r hr
      have hnone : ¬ (0 < r.1.val ∧ i = predecessor π r) := by
        rintro ⟨h0, hp⟩
        obtain ⟨hnext, he⟩ := successor_of_pred π i r h0 hp.symm
        exact hr he
      simp [shift, Matrix.conjTranspose_apply, hnone]
  · have hnone (r : Fin T × I) : ¬ (0 < r.1.val ∧ i = predecessor π r) := by
      rintro ⟨h0, hp⟩
      exact hi (successor_of_pred π i r h0 hp.symm).choose
    have hz : (∑ k, (shift T π)ᴴ i k * shift T π k j) = 0 := by
      simp [shift, Matrix.conjTranspose_apply, hnone]
    rw [hz]
    simp [Matrix.diagonal_apply, hi]

/-- The truncated shift cannot increase the Euclidean norm. -/
theorem shift_norm (T : ℕ) (π : ℕ → Equiv.Perm I) : ‖shift T π‖ ≤ 1 := by
  have hs := Matrix.l2_opNorm_conjTranspose_mul_self (shift T π)
  rw [shift_gram, Matrix.l2_opNorm_diagonal] at hs
  have hd : ‖fun i : Fin T × I => if i.1.val + 1 < T then (1 : ℂ) else 0‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    split <;> simp
  nlinarith [norm_nonneg (shift T π)]

private theorem apply_norm {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (v : EuclideanSpace ℂ J) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  (Matrix.toEuclideanCLM (n := J) (𝕜 := ℂ) M).le_opNorm v

omit [DecidableEq I] in
private theorem sum_norm_sq (v : EuclideanSpace ℂ (I ⊕ I)) :
    ‖v‖ ^ 2 = ‖WithLp.toLp 2 (v.ofLp ∘ Sum.inl)‖ ^ 2 +
      ‖WithLp.toLp 2 (v.ofLp ∘ Sum.inr)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Function.comp_apply]

/-- The off-diagonal Hermitian dilation preserves the norm bound of its
two adjoint blocks. This works also for zero-dimensional sectors. -/
theorem dilation_norm (G : Matrix I I ℂ) : ‖fromBlocks 0 G Gᴴ 0‖ ≤ ‖G‖ := by
  let D := fromBlocks 0 G Gᴴ 0
  change ‖Matrix.toEuclideanCLM (n := I ⊕ I) (𝕜 := ℂ) D‖ ≤ ‖G‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖D.toEuclideanLin v‖ ≤ ‖G‖ * ‖v‖
  let x : EuclideanSpace ℂ I := WithLp.toLp 2 (v.ofLp ∘ Sum.inl)
  let y : EuclideanSpace ℂ I := WithLp.toLp 2 (v.ofLp ∘ Sum.inr)
  have h (i : I ⊕ I) : (D.toEuclideanLin v).ofLp i =
      Sum.elim (G.toEuclideanLin y).ofLp (Gᴴ.toEuclideanLin x).ofLp i := by
    change (D *ᵥ v.ofLp) i = Sum.elim (G *ᵥ y.ofLp) (Gᴴ *ᵥ x.ofLp) i
    simp [D, Matrix.fromBlocks_mulVec, x, y]
  have hl : WithLp.toLp 2 ((D.toEuclideanLin v).ofLp ∘ Sum.inl) = G.toEuclideanLin y := by
    apply WithLp.ofLp_injective
    funext i
    exact h (.inl i)
  have hr : WithLp.toLp 2 ((D.toEuclideanLin v).ofLp ∘ Sum.inr) = Gᴴ.toEuclideanLin x := by
    apply WithLp.ofLp_injective
    funext i
    exact h (.inr i)
  have hupper := apply_norm G y
  have hlower := apply_norm Gᴴ x
  rw [Matrix.l2_opNorm_conjTranspose] at hlower
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg G) (norm_nonneg v))).1
  rw [sum_norm_sq (D.toEuclideanLin v), hl, hr, mul_pow, sum_norm_sq v]
  calc
    _ ≤ (‖G‖ * ‖y‖) ^ 2 + (‖G‖ * ‖x‖) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hupper 2) (pow_le_pow_left₀ (norm_nonneg _) hlower 2)
    _ = _ := by change _ = ‖G‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2); ring

/-- The actual Hermitian hard matrix is a contraction. -/
theorem hard_norm (T : ℕ) (π : ℕ → Equiv.Perm I) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ‖hardMatrix T π ρ‖ ≤ 1 := by
  unfold hardMatrix
  refine (dilation_norm _).trans ?_
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hS : ‖(ρ : ℂ) • shift T π‖ ≤ ρ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
    exact mul_le_of_le_one_right hρ (shift_norm T π)
  have h1 : ‖(1 : Matrix (Fin T × I) (Fin T × I) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp)
  have h := (norm_sub_le _ _).trans (add_le_add h1 hS)
  linarith

/-- The inverse given by the truncated history has the promised bound
with the same damping parameter as the original point values. -/
theorem inverse_norm (T : ℕ) (π : ℕ → Equiv.Perm I) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    let B := inverseHistory T π ρ
    ‖fromBlocks 0 Bᴴ B 0‖ ≤ 2 / (1 - ρ) := by
  let B := inverseHistory T π ρ
  have hY : ‖(ρ : ℂ) • shift T π‖ ≤ ρ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
    exact mul_le_of_le_one_right hρ (shift_norm T π)
  have hs : (∑ k ∈ Finset.range T, ρ ^ k) ≤ (1 - ρ)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (sub_pos.2 hρ1)).2
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg hρ T]
  change ‖fromBlocks 0 Bᴴ B 0‖ ≤ _
  have hBN : ‖B‖ ≤ 2 / (1 - ρ) := by
    unfold B inverseHistory
    rw [norm_smul, Complex.norm_ofNat, div_eq_mul_inv]
    have hbound :
        (∑ k ∈ Finset.range T, ‖((ρ : ℂ) • shift T π) ^ k‖) ≤ ∑ k ∈ Finset.range T, ρ ^ k :=
      Finset.sum_le_sum fun k _ => by
        cases k with
        | zero =>
            rw [pow_zero, pow_zero, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
            exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp)
        | succ k =>
            exact (norm_pow_le' _ (Nat.succ_pos _)).trans (pow_le_pow_left₀ (norm_nonneg _) hY _)
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (hbound.trans hs)) (by norm_num)
  simpa only [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] using
    (dilation_norm Bᴴ).trans (Matrix.l2_opNorm_conjTranspose B ▸ hBN)

/-- The displayed inverse bound controls the least singular value of
the original hard matrix on every vector in both sectors. -/
theorem singular_lower (T : ℕ) (π : ℕ → Equiv.Perm I) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (v : EuclideanSpace ℂ ((Fin T × I) ⊕ (Fin T × I))) :
    ((1 - ρ) / 2) * ‖v‖ ≤ ‖(hardMatrix T π ρ).toEuclideanLin v‖ := by
  let A := hardMatrix T π ρ
  let H := inverseHistory T π ρ
  let B := fromBlocks 0 Hᴴ H 0
  have hv : B.toEuclideanLin (A.toEuclideanLin v) = v := by
    apply WithLp.ofLp_injective
    change B *ᵥ (A *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, (hardMatrix_inverse T π ρ).2, Matrix.one_mulVec]
  have hnorm := apply_norm B (A.toEuclideanLin v)
  rw [hv] at hnorm
  have hprod : ‖v‖ ≤ (2 / (1 - ρ)) * ‖A.toEuclideanLin v‖ :=
    hnorm.trans (mul_le_mul_of_nonneg_right (inverse_norm T π ρ hρ hρ1) (norm_nonneg _))
  have hg : 0 < (1 - ρ) / 2 := div_pos (sub_pos.2 hρ1) (by norm_num)
  rw [mul_comm]
  apply (le_div_iff₀ hg).mp
  calc
    ‖v‖ ≤ (2 / (1 - ρ)) * ‖A.toEuclideanLin v‖ := hprod
    _ = ‖A.toEuclideanLin v‖ / ((1 - ρ) / 2) := by field_simp

end QuantumAlgorithmResearch.QlsParallelDepth.EndpointPromise

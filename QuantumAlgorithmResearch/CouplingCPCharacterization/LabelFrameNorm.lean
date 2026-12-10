import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelFrameEmbedding
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Raw/reference trace norm of the derived label frames -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Matrix
open scoped BigOperators Classical Kronecker

private theorem reference_conjugate_entries {D E r : ℕ}
    (V : Matrix (Fin E) (Fin D) ℂ)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ)
    (a b : Fin E × Fin r) :
    ((V ⊗ₖ (1 : Operator r)) * X * (V ⊗ₖ (1 : Operator r)).conjTranspose) a b =
      ∑ s, ∑ t, X (s, a.2) (t, b.2) * V a.1 s * star (V b.1 t) := by
  have hblock (c : Fin D) (s' : Fin r) :
      ((V ⊗ₖ (1 : Operator r)) * X) a (c, s') =
        ∑ d, V a.1 d * X (d, a.2) (c, s') := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, ite_mul]
  have hstar (c : Fin D) (s' : Fin r) :
      (V ⊗ₖ (1 : Operator r)).conjTranspose (c, s') b =
        if b.2 = s' then star (V b.1 c) else 0 := by
    by_cases h : b.2 = s' <;>
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, h]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hblock, hstar, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem labelRawFrame_conjugate {D N r : ℕ} (basis : Fin D → Reg N)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    labelRawFrame basis X =
      (labelCleanEmbedding basis ⊗ₖ (1 : Operator r)) * X *
        (labelCleanEmbedding basis ⊗ₖ (1 : Operator r)).conjTranspose := by
  ext a b
  rw [reference_conjugate_entries]
  simp only [labelRawFrame, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  by_cases ha : a.1 = bitVecEquiv N (basis s) <;>
    by_cases hb : b.1 = bitVecEquiv N (basis t) <;>
      simp [labelCleanEmbedding, Matrix.single, ha, hb, eq_comm]

theorem labelUniformRawFrame_conjugate {q D N r : ℕ} (label : Fin q → Fin N)
    (basis : Fin D → Reg N) (n : ℕ)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    labelUniformRawFrame label basis n X =
      (labelUniformEmbedding label basis n ⊗ₖ (1 : Operator r)) * X *
        (labelUniformEmbedding label basis n ⊗ₖ (1 : Operator r)).conjTranspose := by
  let c : ℂ := (Real.sqrt (n : ℝ) : ℂ)⁻¹
  have hc : c * star c = (n : ℂ)⁻¹ := by
    have hs : star c = c := by simp [c]
    rw [hs]
    dsimp only [c]
    rw [← _root_.mul_inv_rev, ← pow_two]
    have hsq : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    rw [hsq]
  ext a b
  rw [reference_conjugate_entries]
  simp only [labelUniformRawFrame, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [labelUniformEmbedding_apply, labelUniformEmbedding_apply, star_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, labelPair, Matrix.vecMulVec_apply]
  rw [← hc]
  dsimp only [c]
  ring

private theorem reference_embedding_traceNorm {D E r : ℕ}
    (V : Matrix (Fin E) (Fin D) ℂ) (hV : V.conjTranspose * V = 1)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    Matrix.traceNorm ((V ⊗ₖ (1 : Operator r)) * X * (V ⊗ₖ (1 : Operator r)).conjTranspose) =
      Matrix.traceNorm X := by
  have hr : (V ⊗ₖ (1 : Operator r)).conjTranspose * (V ⊗ₖ (1 : Operator r)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hV, Matrix.one_mul, Matrix.one_kronecker_one]
  rw [Matrix.traceNorm_isometry_right (u := V ⊗ₖ (1 : Operator r)) (by
    unfold Matrix.Isometry
    convert hr using 1; ext i j; simp [Matrix.one_apply])]
  exact Matrix.traceNorm_isometry_left (u := V ⊗ₖ (1 : Operator r)) (by
    unfold Matrix.Isometry
    convert hr using 1; ext i j; simp [Matrix.one_apply])

/-- No raw/reference trace norm is lost at the actual clean physical addresses. -/
theorem labelRawFrame_traceNorm {D N r : ℕ} (basis : Fin D → Reg N)
    (hb : Function.Injective basis) (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    Matrix.traceNorm (labelRawFrame basis X) = Matrix.traceNorm X := by
  rw [labelRawFrame_conjugate]
  exact reference_embedding_traceNorm _ (labelCleanEmbedding_isometry basis hb) X

/-- The uniform-label target preserves every raw/reference trace norm, derived
from injectivity and clean labels rather than supplied as a certificate. -/
theorem labelUniformRawFrame_traceNorm {q D N r : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (basis : Fin D → Reg N)
    (hb : Function.Injective basis) (hl : ∀ s i, basis s (label i) = false)
    (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 2 ^ q)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    Matrix.traceNorm (labelUniformRawFrame label basis n X) = Matrix.traceNorm X := by
  rw [labelUniformRawFrame_conjugate]
  exact reference_embedding_traceNorm _ (labelUniformEmbedding_isometry label hinj basis hb hl n hn0 hn) X

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

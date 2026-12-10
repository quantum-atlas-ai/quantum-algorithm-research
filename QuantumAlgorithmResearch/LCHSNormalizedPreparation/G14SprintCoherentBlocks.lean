module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic.Linarith

/-!
# Operator norms of coherently attenuated blocks

The two blocks act on the same joint vector, with the Euclidean direct-sum norm.
The scalar weights are physical amplitude gains; changing each gain separately
can change conditioning even when each block is uniformly well conditioned.
-/

public section

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Act on both components of a joint vector in their Euclidean direct sum. -/
noncomputable def coherentPair (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  let split := WithLp.prodContinuousLinearEquiv 2 ℂ E F
  split.symm.toContinuousLinearMap.comp ((A.prodMap B).comp split.toContinuousLinearMap)

/-- The physical block-diagonal action has the stated component maps. -/
theorem coherentPair_apply (A : E →L[ℂ] E) (B : F →L[ℂ] F) (x : WithLp 2 (E × F)) :
    coherentPair A B x = WithLp.toLp 2 (A x.fst, B x.snd) := by
  simp [coherentPair, Prod.map]

/-- The operator norm on the Euclidean direct sum is the maximum component operator norm. -/
theorem norm_coherentPair (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    ‖coherentPair A B‖ = max ‖A‖ ‖B‖ := by
  apply le_antisymm
  · apply (coherentPair A B).opNorm_le_bound
    · exact (norm_nonneg A).trans (le_max_left _ _)
    intro x
    have hA := A.le_of_opNorm_le (le_max_left ‖A‖ ‖B‖) x.fst
    have hB := B.le_of_opNorm_le (le_max_right ‖A‖ ‖B‖) x.snd
    have ha := (sq_le_sq₀ (norm_nonneg (A x.fst))
      ((norm_nonneg _).trans hA)).mpr hA
    have hb := (sq_le_sq₀ (norm_nonneg (B x.snd))
      ((norm_nonneg _).trans hB)).mpr hB
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ((norm_nonneg A).trans
      (le_max_left _ _)) (norm_nonneg _))).mp
    rw [coherentPair_apply, WithLp.prod_norm_sq_eq_of_L2, mul_pow,
      WithLp.prod_norm_sq_eq_of_L2, mul_add]
    exact add_le_add (by simpa only [mul_pow, WithLp.toLp_fst] using ha)
      (by simpa only [mul_pow, WithLp.toLp_snd] using hb)
  · apply max_le
    · apply A.opNorm_le_bound (norm_nonneg _)
      intro x
      simpa only [coherentPair_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        map_zero, WithLp.norm_toLp_fst] using
        (coherentPair A B).le_opNorm (WithLp.toLp 2 (x, (0 : F)))
    · apply B.opNorm_le_bound (norm_nonneg _)
      intro x
      simpa only [coherentPair_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        map_zero, WithLp.norm_toLp_snd] using
        (coherentPair A B).le_opNorm (WithLp.toLp 2 ((0 : E), x))

/-- The weighted coherent forward and inverse maps compose to the identity on every input. -/
theorem attenuated_coherentPair_inverse
    (A : E ≃L[ℂ] E) (B : F ≃L[ℂ] F) (a b t : ℝ) (x : WithLp 2 (E × F)) :
    coherentPair ((Real.exp (a * t) : ℂ) • A.symm.toContinuousLinearMap)
        ((Real.exp (b * t) : ℂ) • B.symm.toContinuousLinearMap)
      (coherentPair ((Real.exp (-(a * t)) : ℂ) • A.toContinuousLinearMap)
        ((Real.exp (-(b * t)) : ℂ) • B.toContinuousLinearMap) x) = x := by
  rw [coherentPair_apply, coherentPair_apply]
  change WithLp.toLp 2
    ((Real.exp (a * t) : ℂ) • A.symm ((Real.exp (-(a * t)) : ℂ) • A x.fst),
      (Real.exp (b * t) : ℂ) • B.symm ((Real.exp (-(b * t)) : ℂ) • B x.snd)) = x
  simp only [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
    ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_smul]
  rfl

/-- Unlike a common attenuation, differing block weights enter both extrema
of the operator-norm condition number. -/
theorem attenuated_coherentPair_condition_formula
    (A : E ≃L[ℂ] E) (B : F ≃L[ℂ] F) (a b t : ℝ) :
    ‖coherentPair ((Real.exp (-(a * t)) : ℂ) • A.toContinuousLinearMap)
        ((Real.exp (-(b * t)) : ℂ) • B.toContinuousLinearMap)‖ *
      ‖coherentPair ((Real.exp (a * t) : ℂ) • A.symm.toContinuousLinearMap)
        ((Real.exp (b * t) : ℂ) • B.symm.toContinuousLinearMap)‖ =
    max (Real.exp (-(a * t)) * ‖A.toContinuousLinearMap‖)
        (Real.exp (-(b * t)) * ‖B.toContinuousLinearMap‖) *
      max (Real.exp (a * t) * ‖A.symm.toContinuousLinearMap‖)
        (Real.exp (b * t) * ‖B.symm.toContinuousLinearMap‖) := by
  simp only [norm_coherentPair, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- Equal rescaled forward and inverse norms yield the exact physical condition number with unequal decay. -/
theorem attenuated_coherentPair_condition
    (A : E ≃L[ℂ] E) (B : F ≃L[ℂ] F) {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t)
    (hF : ‖A.toContinuousLinearMap‖ = ‖B.toContinuousLinearMap‖)
    (hI : ‖A.symm.toContinuousLinearMap‖ = ‖B.symm.toContinuousLinearMap‖) :
    ‖coherentPair ((Real.exp (-(a * t)) : ℂ) • A.toContinuousLinearMap)
        ((Real.exp (-(b * t)) : ℂ) • B.toContinuousLinearMap)‖ *
      ‖coherentPair ((Real.exp (a * t) : ℂ) • A.symm.toContinuousLinearMap)
        ((Real.exp (b * t) : ℂ) • B.symm.toContinuousLinearMap)‖ =
    Real.exp ((b - a) * t) *
      (‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖) := by
  have ht' : a * t ≤ b * t := mul_le_mul_of_nonneg_right hab ht
  rw [attenuated_coherentPair_condition_formula, ← hF, ← hI]
  rw [max_eq_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ht'))
    (norm_nonneg _)), max_eq_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht')
    (norm_nonneg _))]
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  rw [sub_mul, sub_eq_add_neg, add_comm]

end QuantumAlgorithmResearch.LCHSNormalizedPreparation

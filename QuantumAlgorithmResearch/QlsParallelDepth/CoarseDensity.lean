module

public import QuantumAlgorithmResearch.QlsParallelDepth.CoarseTrials

/-!

Return the first successful trial, with a fixed fallback on total
failure. The resulting density matrix satisfies the refinement input
contract without a normalization or overlap premise on that density.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.CoarseDensity

open CoarseTrials Postselection

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Conditional on any successful attempt, normalize its actual vector.
The other outcome returns the prescribed normalized fallback vector. -/
noncomputable def output (budget : ℕ) (y b : EuclideanSpace ℂ I) : Matrix I I ℂ :=
  let p := ‖y‖ ^ 2
  let s := 1 - CoarseTrials.failure (List.replicate (12 * budget * budget) p)
  ((s / p : ℝ) : ℂ) • solutionProjector y.ofLp +
    ((1 - s : ℝ) : ℂ) • solutionProjector b.ofLp

omit [DecidableEq I] in
private theorem outer_trace (y : EuclideanSpace ℂ I) :
    (solutionProjector y.ofLp).trace = (‖y‖ ^ 2 : ℝ) := by
  rw [solutionProjector, Matrix.trace_vecMulVec, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  change y.ofLp i * (starRingEnd ℂ) (y.ofLp i) = _
  rw [Complex.mul_conj, Complex.sq_norm]

omit [DecidableEq I] in
private theorem overlap_pure (x y : EuclideanSpace ℂ I) :
    solutionOverlap (solutionProjector y.ofLp) x.ofLp = ‖⟪x, y⟫_ℂ‖ ^ 2 := by
  rw [solutionOverlap, solutionProjector, Matrix.vecMulVec_mulVec, dotProduct_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, EuclideanSpace.inner_eq_star_dotProduct]
  rw [Matrix.star_dotProduct y.ofLp x.ofLp]
  change ((star x.ofLp ⬝ᵥ y.ofLp) * (starRingEnd ℂ) (star x.ofLp ⬝ᵥ y.ofLp)).re = _
  rw [Complex.mul_conj, Complex.sq_norm, Complex.ofReal_re, dotProduct_comm (star x.ofLp) y.ofLp]

omit [DecidableEq I] in
/-- The derived density matrix is positive, has trace norm one and has
enough inverse-state overlap for the high-precision consumer. -/
theorem output_contract (budget : ℕ) (hb : 0 < budget) (x y b : EuclideanSpace ℂ I) (a : ℝ)
    (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) (hbf : ‖b‖ = 1)
    (ha : (budget : ℝ)⁻¹ ≤ a) (herror : ‖y - (a : ℂ) • x‖ ≤ a / 16) :
    let ρ := output budget y b
    ρ.PosSemidef ∧ ρ.traceNorm = 1 ∧ 1 / 2 ≤ solutionOverlap ρ x.ofLp := by
  let n := 12 * budget * budget
  let p := ‖y‖ ^ 2
  let s := 1 - CoarseTrials.failure (List.replicate n p)
  have hbudget : (0 : ℝ) < budget := by exact_mod_cast hb
  have ha' : 0 < a := (inv_pos.2 hbudget).trans_le ha
  have hp0 : 0 < p := (sq_pos_of_pos (by linarith : (0 : ℝ) < a / 2)).trans_le
    (single_trial x y a ha' hx herror).1
  have hp1 : p ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  have hf : CoarseTrials.failure (List.replicate n p) = (1 - p) ^ n := by simp [CoarseTrials.failure, List.map_replicate]
  have hs0 : 0 ≤ s := by
    change 0 ≤ 1 - CoarseTrials.failure (List.replicate n p)
    rw [hf]
    exact sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hp1) (by linarith))
  have hs1 : s ≤ 1 := by
    change 1 - CoarseTrials.failure (List.replicate n p) ≤ 1
    rw [hf]
    linarith [pow_nonneg (sub_nonneg.2 hp1) n]
  have hρ : (output budget y b).PosSemidef := by
    change (((s / p : ℝ) : ℂ) • solutionProjector y.ofLp +
      ((1 - s : ℝ) : ℂ) • solutionProjector b.ofLp).PosSemidef
    exact ((Matrix.posSemidef_vecMulVec_self_star y.ofLp).smul (by
      exact_mod_cast div_nonneg hs0 hp0.le)).add
        ((Matrix.posSemidef_vecMulVec_self_star b.ofLp).smul (by exact_mod_cast sub_nonneg.2 hs1))
  have ht : (output budget y b).trace = 1 := by
    change ((((s / p : ℝ) : ℂ) • solutionProjector y.ofLp) +
      ((1 - s : ℝ) : ℂ) • solutionProjector b.ofLp).trace = 1
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, outer_trace, outer_trace,
      hbf, one_pow, Complex.ofReal_one, smul_eq_mul, smul_eq_mul, mul_one,
      ← Complex.ofReal_mul, div_mul_cancel₀ _ hp0.ne', ← Complex.ofReal_add]
    norm_num
  refine ⟨hρ, Complex.ofReal_injective (hρ.traceNorm_eq_trace.trans ht), ?_⟩
  have hOV : solutionOverlap (output budget y b) x.ofLp =
      s * (‖⟪x, y⟫_ℂ‖ ^ 2 / p) + (1 - s) * ‖⟪x, b⟫_ℂ‖ ^ 2 := by
    change solutionOverlap (((s / p : ℝ) : ℂ) • solutionProjector y.ofLp +
      ((1 - s : ℝ) : ℂ) • solutionProjector b.ofLp) x.ofLp = _
    rw [solutionOverlap, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    change s / p * solutionOverlap (solutionProjector y.ofLp) x.ofLp +
      (1 - s) * solutionOverlap (solutionProjector b.ofLp) x.ofLp = _
    rw [overlap_pure, overlap_pure]
    ring
  rw [hOV]
  exact uniform_coarse budget hb x y a (‖⟪x, b⟫_ℂ‖ ^ 2) hx hy ha herror (sq_nonneg _)

end QuantumAlgorithmResearch.QlsParallelDepth.CoarseDensity

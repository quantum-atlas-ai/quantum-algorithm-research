module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.RecordEnvelope
public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.SourceFamily
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Born records and the source-state accuracy witness
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator

@[expose] public section

variable {Y E S : Type} [Fintype Y] [Fintype E] [Fintype S]

/-- Trace out the environment of one output record, keeping its unnormalized density. -/
noncomputable def recordDensity (φ : EuclideanSpace ℂ (Y × (E × S))) (y : Y) :
    Matrix S S ℂ :=
  fun i j => ∑ e : E, φ (y, e, i) * star (φ (y, e, j))

/-- Read the real expectation of the permutation on the observed system. -/
noncomputable def permutationScore (σ : Equiv.Perm S) (D : Matrix S S ℂ) : ℝ :=
  ∑ i, (D i (σ i)).re

omit [Fintype Y] in
/-- A diagonal record of the lifted permutation is exactly the score of the reduced density. -/
theorem recordFunction_eq_score (σ : Equiv.Perm S)
    (φ : ℝ → EuclideanSpace ℂ (Y × (E × S))) (y : Y) (t : ℝ) :
    recordFunction (Equiv.prodCongr (Equiv.refl E) σ) φ y t =
      permutationScore σ (recordDensity (φ t) y) := by
  unfold recordFunction recordCoefficient stateDensity permutationScore recordDensity
  simp only [Fintype.sum_prod_type, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, vecMulVec_apply,
    Pi.star_apply, Complex.re_sum]
  rw [sum_comm]

/-- The score is the trace against the permutation's inverse matrix. -/
theorem permutationScore_eq_trace [DecidableEq S] (σ : Equiv.Perm S) (D : Matrix S S ℂ) :
    permutationScore σ D = (D * Equiv.Perm.permMatrix ℂ (σ⁻¹)).trace.re := by
  unfold permutationScore Matrix.trace
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro i _
  congr 1
  change D i (σ i) = ((D i) ᵥ* Equiv.Perm.permMatrix ℂ (σ⁻¹)) i
  rw [Matrix.vecMul_permMatrix]
  rfl

/-- A permutation expectation changes by at most the trace norm of the density difference. -/
theorem permutationScore_trace_bound [DecidableEq S] (σ : Equiv.Perm S) (D T : Matrix S S ℂ) :
    |permutationScore σ D - permutationScore σ T| ≤ (D - T).traceNorm := by
  have hd : permutationScore σ D - permutationScore σ T = permutationScore σ (D - T) := by
    unfold permutationScore
    rw [← sum_sub_distrib]
    simp
  rw [hd, permutationScore_eq_trace]
  let P := Equiv.Perm.permMatrix ℂ (σ⁻¹)
  change |((D - T) * P).trace.re| ≤ _
  calc
    _ ≤ ‖((D - T) * P).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ((D - T) * P).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ (D - T).traceNorm * ‖P‖ := Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Matrix.permMatrix_l2_opNorm_le (σ⁻¹))
        (Matrix.traceNorm_nonneg (D - T))

/-- Scaling by the actual record probability converts conditional trace distance into an
unnormalized trace norm, with its original factor of two. -/
theorem conditional_trace_to_record (D T : Matrix S S ℂ) {mass ε : ℝ}
    (hm : 0 < mass) (ha : (((mass⁻¹ : ℝ) : ℂ) • D - T).traceNorm / 2 ≤ ε) :
    (D - (mass : ℂ) • T).traceNorm ≤ 2 * ε * mass := by
  have he : (mass : ℂ) • (((mass⁻¹ : ℝ) : ℂ) • D - T) = D - (mass : ℂ) • T := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hm.ne', Complex.ofReal_one,
      one_smul]
  rw [← he, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).mp ha) hm.le
  linarith only [hh]

/-- The normalized rank-one target drawn from the two-mode source has the same direction as
its physical solution. -/
noncomputable def twoModeTarget {m : ℕ} (head tail : Fin m) (u v : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  (((u ^ 2 + v ^ 2)⁻¹ : ℝ) : ℂ) •
    vecMulVec (twoMode head tail u v : Fin m → ℂ) (star (twoMode head tail u v : Fin m → ℂ))

/-- The head-tail swap has observable expectation 2uv/(u²+v²) on the normalized two-mode
solution, including zero on the fine source. -/
theorem twoMode_swap_score {m : ℕ} {head tail : Fin m} (hne : head ≠ tail) (u v : ℝ) :
    permutationScore (Equiv.swap head tail) (twoModeTarget head tail u v) =
      2 * u * v / (u ^ 2 + v ^ 2) := by
  unfold permutationScore twoModeTarget
  have hh (i : Fin m) :
      (((((u ^ 2 + v ^ 2)⁻¹ : ℝ) : ℂ) •
        vecMulVec (twoMode head tail u v : Fin m → ℂ) (star (twoMode head tail u v : Fin m → ℂ)))
        i (Equiv.swap head tail i)).re =
      (if i = head then u * v / (u ^ 2 + v ^ 2) else 0) +
        (if i = tail then u * v / (u ^ 2 + v ^ 2) else 0) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, vecMulVec_apply, Pi.star_apply]
    by_cases hi : i = head
    · subst i
      rw [Equiv.swap_apply_left]
      have ha : twoMode head tail u v head = (u : ℂ) := by simp [twoMode]
      have hb : twoMode head tail u v tail = (v : ℂ) := by simp [twoMode, hne.symm]
      rw [ha, hb]
      simp [hne]
      ring
    by_cases ht : i = tail
    · subst i
      rw [Equiv.swap_apply_right]
      have ha : twoMode head tail u v head = (u : ℂ) := by simp [twoMode]
      have hb : twoMode head tail u v tail = (v : ℂ) := by simp [twoMode, hne.symm]
      rw [ha, hb]
      simp [hne.symm]
      ring
    · simp [twoMode, hi, ht]
  simp_rw [hh]
  rw [sum_add_distrib]
  simp
  ring

/-- The pure target is the normalized density associated with the actual solution amplitude. -/
noncomputable def solutionTarget (x : EuclideanSpace ℂ S) : Matrix S S ℂ :=
  (((‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) • vecMulVec (x : S → ℂ) (star (x : S → ℂ))

/-- For a two-mode solution its target density is the explicit rank-one matrix. -/
theorem twoMode_solution_target {m : ℕ} {head tail : Fin m} (hne : head ≠ tail) (u v : ℝ) :
    solutionTarget (twoMode head tail u v) = twoModeTarget head tail u v := by
  unfold solutionTarget twoModeTarget
  rw [twoMode_norm_sq hne]

/-- The accuracy contract on a successful quantum record, with its true Born mass multiplying
the trace-distance target. -/
def AccurateRecords (φ : EuclideanSpace ℂ (Y × (E × S)))
    (target : Matrix S S ℂ) (ε : ℝ) : Prop :=
  ∃ good : Finset Y,
    (2 / 3 ≤ ∑ y ∈ good, permutationScore (Equiv.refl S) (recordDensity φ y)) ∧
    ∀ y ∈ good,
      let m := permutationScore (Equiv.refl S) (recordDensity φ y)
      (recordDensity φ y - (m : ℂ) • target).traceNorm ≤ 2 * ε * m

omit [Fintype Y] in
/-- A certified accuracy event gives the actual Born masses and witness errors used in the
purified lower bound. -/
theorem accurateRecords_score [DecidableEq S] (σ : Equiv.Perm S)
    (φ : ℝ → EuclideanSpace ℂ (Y × (E × S))) (t ε : ℝ) (T : Matrix S S ℂ)
    (h : AccurateRecords (φ t) T ε) :
    let m := recordFunction (Equiv.refl (E × S)) φ
    let f := recordFunction (Equiv.prodCongr (Equiv.refl E) σ) φ
    ∃ good : Finset Y, (2 / 3 ≤ ∑ y ∈ good, m y t) ∧
      ∀ y ∈ good, |f y t - m y t * permutationScore σ T| ≤ 2 * ε * m y t := by
  have hrefl : Equiv.prodCongr (Equiv.refl E) (Equiv.refl S) = Equiv.refl (E × S) := by
    ext p <;> rfl
  simp_rw [← hrefl, recordFunction_eq_score]
  obtain ⟨good, hg, hh⟩ := h
  refine ⟨good, hg, fun y hy => ?_⟩
  let m := permutationScore (Equiv.refl S) (recordDensity (φ t) y)
  have hm : permutationScore σ ((m : ℂ) • T) = m * permutationScore σ T := by
    unfold permutationScore
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp
  change |permutationScore σ (recordDensity (φ t) y) - m * permutationScore σ T| ≤ 2 * ε * m
  rw [← hm]
  exact (permutationScore_trace_bound σ _ _).trans (hh y hy)

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CountedProgram
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ConvexCertificate
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! # Literal mass of the coefficients returned by the actual convex program

Accepted finite rational input gives nonnegative returned coefficients.  Their
central-plus-paired-sign mass is exactly the rational budget computed from the
same input.  The equality follows from the actual evaluator at one, not from an
unknown spectral factor, and includes zero bandwidth.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators


private theorem laurentEval_one_mass (m : ℕ) (c : Fin (m + 1) → ℝ) :
    (laurentEval c 1).re =
      c 0 + 2 * (∑ i : Fin (m + 1), if i.val = 0 then 0 else c i) := by
  classical
  have hzero (i : Fin (m + 1)) : i.val = 0 ↔ i = (0 : Fin (m + 1)) := by
    constructor
    · intro hi
      apply Fin.ext
      simpa using hi
    · rintro rfl
      rfl
  have hcentral : (∑ i : Fin (m + 1), if i.val = 0 then c i else 0) = c 0 := by
    simp [hzero]
  unfold laurentEval
  rw [Complex.re_sum]
  calc
    _ = (∑ i : Fin (m + 1), if i.val = 0 then c i else 0) +
        2 * (∑ i : Fin (m + 1), if i.val = 0 then 0 else c i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val = 0 <;> simp [hi, two_mul, mul_add]
    _ = _ := by rw [hcentral]

/-- G13: the same executed coefficient vector is nonnegative and has exact
literal mass equal to the strictly positive input-derived profile budget. -/
theorem convex_run_mass_certificate :
    ∀ (n : ℕ) (p : Fin (n + 2) → ℚ), convexAccept p = true →
      let c : Fin (n + 1) → ℝ := fun l => ((convexCoefficientsVectorRun p).value l : ℝ)
      (∀ l, 0 ≤ c l) ∧
      (c 0 + 2 * (∑ l : Fin (n + 1), if l.val = 0 then 0 else c l)) =
        (convexBudget p : ℝ) ∧
      0 < (convexBudget p : ℝ) := by
  intro n p haccept
  classical
  let c : Fin (n + 1) → ℝ := fun l => ((convexCoefficientsVectorRun p).value l : ℝ)
  have ha : (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ 0 < p 0 ∧ 0 < p 1 :=
    of_decide_eq_true haccept
  have hq (l : Fin (n + 1)) : 0 ≤ convexProfileCoefficients p l := by
    unfold convexProfileCoefficients
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact mul_nonneg (mul_nonneg (ha.1 i) (ha.1 j)) (Nat.cast_nonneg _)
    · exact le_rfl
  have hc : ∀ l, 0 ≤ c l := by
    intro l
    change (0 : ℝ) ≤ ((convexCoefficientsVectorRun p).value l : ℝ)
    rw [convex_coefficients_vector_run_correct n p]
    exact_mod_cast hq l
  have hdata := convex_input_certificate n p haccept
  have hmass : c 0 + 2 * (∑ l : Fin (n + 1), if l.val = 0 then 0 else c l) =
      (convexBudget p : ℝ) := by
    calc
      _ = (laurentEval c 1).re := (laurentEval_one_mass n c).symm
      _ = convexProfile p 1 := by
        simpa only [Complex.ofReal_re] using
          congrArg Complex.re (convex_coefficients_run_laurent_correct n p 1 (by simp))
      _ = (convexBudget p : ℝ) := hdata.2.2.2.1
  have hlo := (hdata.2.2.2.2 1 (by simp)).1
  rw [hdata.2.2.2.1] at hlo
  change (∀ l, 0 ≤ c l) ∧
    (c 0 + 2 * (∑ l : Fin (n + 1), if l.val = 0 then 0 else c l)) =
      (convexBudget p : ℝ) ∧
    0 < (convexBudget p : ℝ)
  exact ⟨hc, hmass, hdata.2.2.1.trans_le hlo⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

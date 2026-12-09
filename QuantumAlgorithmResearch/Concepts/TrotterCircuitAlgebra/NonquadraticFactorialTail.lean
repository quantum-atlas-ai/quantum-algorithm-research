module

public import Qatlib.Concepts.TrotterFormula.GeneralOrder.GeneralTrotterOrderConsumers
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open scoped Classical BigOperators

private theorem factorialSeries_term_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℕ → E) (K A t : ℝ)
    (hc : ∀ n, ‖c n‖ ≤ K * A^n / (n.factorial : ℝ)) (n : ℕ) :
    ‖t^n • c n‖ ≤ K * (|t| * A)^n / (n.factorial : ℝ) := by
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  calc
    _ ≤ |t|^n * (K * A^n / (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (hc n) (by positivity)
    _ = _ := by rw [mul_pow]; ring

private theorem factorialSeries_norm_tail_summable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℕ → E) (K A t : ℝ) (m : ℕ) (hA : 0 ≤ A)
    (hc : ∀ n, ‖c n‖ ≤ K * A^n / (n.factorial : ℝ)) :
    Summable (fun n : ℕ => ‖t^(n+m) • c (n+m)‖) := by
  have hs := (general_trotter_scalar_tail (|t| * A)
    (mul_nonneg (abs_nonneg t) hA) m).1
  apply (hs.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  simpa only [mul_div_assoc] using! factorialSeries_term_bound c K A t hc (n+m)

/-- A factorial coefficient majorant gives the full Taylor tail at every real
time. No vanishing or coefficient-matching hypotheses are needed. -/
theorem factorialSeries_taylor_tail {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [_completeE : CompleteSpace E]
    (c : ℕ → E) (F : E) (K A t : ℝ) (m : ℕ)
    (hF : HasSum (fun n : ℕ => t^n • c n) F) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hc : ∀ n, ‖c n‖ ≤ K * A^n / (n.factorial : ℝ)) :
    ‖F - ∑ n ∈ Finset.range m, t^n • c n‖ ≤
      K * (|t| * A)^m / (m.factorial : ℝ) * Real.exp (|t| * A) := by
  have hn := factorialSeries_norm_tail_summable c K A t m hA hc
  have he : F - ∑ n ∈ Finset.range m, t^n • c n =
      ∑' n : ℕ, t^(n+m) • c (n+m) := by
    have hs := hF.summable.sum_add_tsum_nat_add m
    rw [hF.tsum_eq] at hs
    rw [← hs]
    abel
  rw [he]
  obtain ⟨hs, hb⟩ := general_trotter_scalar_tail (|t| * A)
    (mul_nonneg (abs_nonneg t) hA) m
  calc
    _ ≤ ∑' n : ℕ, ‖t^(n+m) • c (n+m)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, K * ((|t| * A)^(n+m) / ((n+m).factorial : ℝ)) :=
      hn.tsum_le_tsum (fun n => by
        simpa only [mul_div_assoc] using! factorialSeries_term_bound c K A t hc (n+m))
        (hs.mul_left K)
    _ = K * ∑' n : ℕ, (|t| * A)^(n+m) / ((n+m).factorial : ℝ) := tsum_mul_left
    _ ≤ K * (((|t| * A)^m / (m.factorial : ℝ)) * Real.exp (|t| * A)) :=
      mul_le_mul_of_nonneg_left hb hK
    _ = _ := by ring

/-- On the inverse-majorant time window the same factorial tail has the
uniform constant three, including zero time and degree zero. -/
theorem factorialSeries_taylor_tail_small_window {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (c : ℕ → E) (F : E) (K A t : ℝ) (m : ℕ)
    (hF : HasSum (fun n : ℕ => t^n • c n) F) (hK : 0 ≤ K) (hA : 0 < A)
    (hc : ∀ n, ‖c n‖ ≤ K * A^n / (n.factorial : ℝ)) (ht : |t| ≤ A⁻¹) :
    ‖F - ∑ n ∈ Finset.range m, t^n • c n‖ ≤
      3 * K * A^m / (m.factorial : ℝ) * |t|^m := by
  have hprod : |t| * A ≤ 1 := by
    apply (le_div_iff₀ hA).mp
    simpa only [one_div] using! ht
  have he : Real.exp (|t| * A) ≤ 3 :=
    (Real.exp_le_exp.mpr hprod).trans Real.exp_one_lt_three.le
  calc
    _ ≤ K * (|t| * A)^m / (m.factorial : ℝ) * Real.exp (|t| * A) :=
      factorialSeries_taylor_tail c F K A t m hF hK hA.le hc
    _ ≤ K * (|t| * A)^m / (m.factorial : ℝ) * 3 :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [mul_pow]; ring

#print axioms factorialSeries_taylor_tail
#print axioms factorialSeries_taylor_tail_small_window

end TrotterNonquadraticResearch

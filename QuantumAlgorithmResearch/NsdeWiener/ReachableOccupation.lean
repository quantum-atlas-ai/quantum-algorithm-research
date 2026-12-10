module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Tactic.Ring

/-!

# Interval lower bounds for a reachable innovation

The leading signed transfer monomial persists through integration.
Squaring and integrating this bound yields the variance gain for a
fixed-length final window.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- A monomial lower bound on a transfer kernel integrates to the
corresponding lower bound on its primitive. -/
public theorem transfer_primitive_ge_monomial
    (f : ℝ → ℝ) (c L : ℝ) (k : ℕ) (hL : 0 ≤ L) (hf : Continuous f)
    (h : ∀ t ∈ Set.Icc 0 L, c * t ^ k ≤ f t) :
    c * L ^ (k + 1) / ((k : ℝ) + 1) ≤ ∫ t in (0 : ℝ)..L, f t := by
  calc
    _ = ∫ t in (0 : ℝ)..L, c * t ^ k := by
      rw [intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero k), sub_zero]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on hL
      ((continuous_const.mul (continuous_id.pow k)).intervalIntegrable 0 L)
      (hf.intervalIntegrable 0 L) h

/-- A nonnegative signed transfer lower bound yields a lower bound on
the integrated squared innovation kernel. -/
public theorem innovation_variance_ge_monomial
    (f : ℝ → ℝ) (c L : ℝ) (k : ℕ) (hc : 0 ≤ c) (hL : 0 ≤ L) (hf : Continuous f)
    (h : ∀ t ∈ Set.Icc 0 L, c * t ^ k ≤ f t) :
    c ^ 2 * L ^ (2 * k + 1) / (((2 * k : ℕ) : ℝ) + 1) ≤
      ∫ t in (0 : ℝ)..L, f t ^ 2 := by
  apply transfer_primitive_ge_monomial (fun t => f t ^ 2) (c ^ 2) L (2 * k) hL (hf.pow 2)
  intro t ht
  calc
    _ = (c * t ^ k) ^ 2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hc (pow_nonneg ht.1 _)) (h t ht) 2

end QuantumAlgorithmResearch.NsdeWiener

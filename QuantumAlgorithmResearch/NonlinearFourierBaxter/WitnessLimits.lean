import QuantumAlgorithmResearch.NonlinearFourierBaxter.Moments
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed

open scoped BigOperators Topology
open Filter Finset

namespace L19

noncomputable section

/-- The common pointwise upper envelope for the signed polynomials. -/
def marginEnvelope (C : ℝ) (v : ℕ) : ℝ := C * ((v : ℝ) + 1) * (1 / 2 : ℝ) ^ v

private theorem shifted_poly_decay (n : ℕ) (b : ℝ) (hb : 0 < b) (hb1 : b < 1) :
    Tendsto (fun v : ℕ => ((v : ℝ) + 1) ^ n * b ^ v) atTop (𝓝 0) := by
  have hs := (tendsto_pow_const_mul_const_pow_of_lt_one n hb.le hb1).comp (tendsto_add_atTop_nat 1)
  have hs' := hs.div_const b
  convert hs' using 1
  · ext v
    change ((v : ℝ) + 1) ^ n * b ^ v = (((v + 1 : ℕ) : ℝ) ^ n * b ^ (v + 1)) / b
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  · simp

private theorem envelope_tendsto (C : ℝ) : Tendsto (marginEnvelope C) atTop (𝓝 0) := by
  have he := (shifted_poly_decay 1 (1 / 2) (by norm_num) (by norm_num)).const_mul C
  change Tendsto (fun v : ℕ => C * ((v : ℝ) + 1) * (1 / 2 : ℝ) ^ v) atTop (𝓝 0)
  simpa only [pow_one, mul_zero, mul_assoc] using he

private theorem layer_error_tendsto (C : ℝ) (k : ℕ) :
    Tendsto (fun v : ℕ => ((2 : ℝ) ^ v) ^ (2 * k) * marginEnvelope C v ^ (2 * k + 2))
      atTop (𝓝 0) := by
  let l := 2 * k + 2
  have he := (shifted_poly_decay l (1 / 4) (by norm_num) (by norm_num)).const_mul (C ^ l)
  have he' : (fun v : ℕ => ((2 : ℝ) ^ v) ^ (2 * k) * marginEnvelope C v ^ l) =
      fun v : ℕ => C ^ l * (((v : ℝ) + 1) ^ l * (1 / 4 : ℝ) ^ v) := by
    funext v
    have h4 : (1 / 4 : ℝ) ^ v = (((2 : ℝ) ^ v) ^ 2)⁻¹ := by
      calc
        _ = (((2 : ℝ) ^ 2)⁻¹) ^ v := by norm_num
        _ = (((2 : ℝ) ^ 2) ^ v)⁻¹ := by rw [inv_pow]
        _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 v]
    rw [marginEnvelope, h4, one_div_pow, one_div, mul_pow, mul_pow]
    have h2 : ((2 : ℝ) ^ v) ≠ 0 := by positivity
    rw [inv_pow, show l = 2 * k + 2 from rfl, pow_add]
    field_simp
    ring
  rw [he']
  simpa using he

private theorem descending_ratio_tendsto (n : ℕ) :
    Tendsto (fun v : ℕ => ((4 ^ v : ℕ).descFactorial n : ℝ) / ((4 : ℝ) ^ v) ^ n)
      atTop (𝓝 1) := by
  have htop : Tendsto (fun v : ℕ => (4 : ℝ) ^ v) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h_inv := tendsto_inv_atTop_zero.comp htop
  have hsingle (i : ℕ) : Tendsto (fun v : ℕ => ((4 ^ v - i : ℕ) : ℝ) / (4 : ℝ) ^ v)
      atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hconst.sub (h_inv.const_mul (i : ℝ))
    have h' : Tendsto (fun v : ℕ => 1 - (i : ℝ) * ((4 : ℝ) ^ v)⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_apply, mul_zero, sub_zero] using h
    apply h'.congr'
    filter_upwards [eventually_ge_atTop i] with v hv
    have hi : i ≤ (4 ^ v : ℕ) := hv.trans (Nat.lt_pow_self (by decide : 1 < 4)).le
    rw [Nat.cast_sub hi, Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self (by positivity),
      div_eq_mul_inv]
  have ht := tendsto_finsetProd (s := range n) (fun i _ => hsingle i)
  have he (v : ℕ) : ((4 ^ v : ℕ).descFactorial n : ℝ) / ((4 : ℝ) ^ v) ^ n =
      ∏ i ∈ range n, ((4 ^ v - i : ℕ) : ℝ) / (4 : ℝ) ^ v := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, prod_div_distrib, prod_const, card_range]
  simpa only [← he, prod_const_one] using ht

private theorem layer_leading_tendsto (M : ℝ) (n : ℕ) :
    Tendsto (fun v : ℕ => ((4 ^ v : ℕ).descFactorial n : ℝ) * (M / (4 : ℝ) ^ v) ^ n)
      atTop (𝓝 (M ^ n)) := by
  have ht := (descending_ratio_tendsto n).mul_const (M ^ n)
  have he (v : ℕ) :
      ((4 ^ v : ℕ).descFactorial n : ℝ) / ((4 : ℝ) ^ v) ^ n * M ^ n =
        ((4 ^ v : ℕ).descFactorial n : ℝ) * (M / (4 : ℝ) ^ v) ^ n := by
    rw [div_pow]
    ring
  simpa only [he, one_mul] using ht

/-- One scale simultaneously enforces the pointwise margin and makes
the total finite-layer loss arbitrarily small. -/
theorem exists_witness_scale (M C τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε) (K : ℕ) :
    ∃ v : ℕ, marginEnvelope C v ≤ τ ∧
      (∑ k ∈ range (K + 1), M ^ (2 * k)) ≤
        (∑ k ∈ range (K + 1),
          (((4 ^ v : ℕ).descFactorial (2 * k) : ℝ) * (M / (4 : ℝ) ^ v) ^ (2 * k) -
            ((2 : ℝ) ^ v) ^ (2 * k) * marginEnvelope C v ^ (2 * k + 2))) + ε := by
  have hm := (tendsto_order.mp (envelope_tendsto C)).2 τ hτ
  let L (v k : ℕ) : ℝ :=
    ((4 ^ v : ℕ).descFactorial (2 * k) : ℝ) * (M / (4 : ℝ) ^ v) ^ (2 * k) -
      ((2 : ℝ) ^ v) ^ (2 * k) * marginEnvelope C v ^ (2 * k + 2)
  have hL (k : ℕ) : Tendsto (fun v => L v k) atTop (𝓝 (M ^ (2 * k))) := by
    simpa only [sub_zero] using (layer_leading_tendsto M (2 * k)).sub (layer_error_tendsto C k)
  let b := ∑ k ∈ range (K + 1), M ^ (2 * k)
  have hsum : Tendsto (fun v => ∑ k ∈ range (K + 1), L v k) atTop (𝓝 b) :=
    tendsto_finsetSum _ fun k _ => hL k
  have hs := (tendsto_order.mp hsum).1 (b - ε) (by linarith)
  obtain ⟨v, hv, hv'⟩ := (hm.and hs).exists
  exact ⟨v, hv.le, by change b ≤ _; linarith⟩

end

end L19

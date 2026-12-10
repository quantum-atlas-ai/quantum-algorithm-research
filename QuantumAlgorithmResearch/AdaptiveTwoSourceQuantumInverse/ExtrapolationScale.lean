module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Choosing the extrapolation degree at small noise
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Filter
open scoped Topology

public section

/-- A geometric scale brackets every sufficiently small positive value by consecutive powers. -/
private theorem geometric_bracket {D ρ : ℝ} (hD : 1 < D) (hρ : 0 < ρ) (N : ℕ)
    (hSmall : ρ ≤ 1 / (D ^ 2) ^ N) :
    ∃ n : ℕ, N ≤ n ∧ (D ^ 2) ^ n * ρ ≤ 1 ∧ 1 < (D ^ 2) ^ (n + 1) * ρ := by
  have hD₂ : 1 < D ^ 2 := by nlinarith
  have hExists : ∃ k : ℕ, 1 < (D ^ 2) ^ k * ρ := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ρ) hD₂
    exact ⟨k, by simpa [mul_comm] using (div_lt_iff₀ hρ).mp hk⟩
  let k := Nat.find hExists
  have hk := Nat.find_spec hExists
  have hN : (D ^ 2) ^ N * ρ ≤ 1 := by
    simpa only [mul_comm] using (le_div_iff₀ (show 0 < (D ^ 2) ^ N by positivity)).mp hSmall
  have hkN : N < k := by
    by_contra! hn
    have hmon := pow_le_pow_right₀ hD₂.le hn
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hmon hρ.le).trans hN)) hk
  have hpred : k - 1 + 1 = k := by omega
  refine ⟨k - 1, by omega, le_of_not_gt (Nat.find_min hExists (by omega)), ?_⟩
  rwa [hpred]

/-- At sufficiently small positive cube-root noise, a logarithmic-scale polynomial degree
makes the squared fine accuracy and factorial remainder together smaller than the rough signal. -/
theorem exists_extrapolation_degree (D C W : ℝ)
    (hD : 1 < D) (hC : 0 ≤ C) (hW : 0 ≤ W) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ n : ℕ, 0 < n ∧
        D ^ n * (C * ρ ^ 2) * W + (D ^ n + 1) * ((12 * (n + 1) + 1 : ℝ) / n.factorial) <
          ρ / 12 := by
  have hDpos : 0 < D := by linarith
  have ha : Tendsto (fun n : ℕ => (C * W) * (D⁻¹) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hDpos.le) ((inv_lt_one₀ hDpos).2 hD)).const_mul (C * W)
  have hb : Tendsto (fun n : ℕ => (26 * D ^ 2) * ((2 * D ^ 3) ^ n / n.factorial))
      atTop (𝓝 0) := by
    refine (FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop (26 * D ^ 2)
      (2 * D ^ 3) 0).congr ?_
    intro k
    rw [Nat.sub_zero]
    ring
  have hab := (ha.add hb)
  rw [zero_add] at hab
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hab.eventually_lt_const (show (0 : ℝ) < 1 / 12 by norm_num))
  refine ⟨1 / (D ^ 2) ^ (N + 1), by positivity, ?_⟩
  intro ρ hρ hSmall
  obtain ⟨n, hn, hu, hl⟩ := geometric_bracket hD hρ (N + 1) hSmall
  refine ⟨n, by omega, ?_⟩
  have hDn : 0 < D ^ n := pow_pos hDpos _
  have hDf : 0 < (n.factorial : ℝ) := by positivity
  have hOne : 1 ≤ D ^ n := one_le_pow₀ hD.le
  have hU : D ^ n * ρ ≤ (D⁻¹) ^ n := by
    rw [inv_pow, ← one_div, le_div_iff₀ hDn]
    calc
      _ = (D ^ n * D ^ n) * ρ := by ring
      _ = (D ^ 2) ^ n * ρ := by rw [← mul_pow, pow_two]
      _ ≤ _ := hu
  have hFine : D ^ n * (C * ρ ^ 2) * W ≤ ρ * ((C * W) * (D⁻¹) ^ n) := by
    have h := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ ρ * (C * W))
    linarith only [h]
  have hPoly : (12 * (n + 1) + 1 : ℝ) ≤ 13 * 2 ^ n := by
    have haux (k : ℕ) : k + 1 ≤ (2 : ℕ) ^ k := by
      induction k with
      | zero => simp
      | succ n ih => rw [pow_succ]; omega
    have h := (show (n : ℝ) + 1 ≤ 2 ^ n by exact_mod_cast haux n)
    linarith
  have hTail :
      (D ^ n + 1) * ((12 * (n + 1) + 1 : ℝ) / n.factorial) ≤
        ρ * ((26 * D ^ 2) * ((2 * D ^ 3) ^ n / n.factorial)) := by
    calc
      _ ≤ (2 * D ^ n) * ((13 * 2 ^ n) / n.factorial) := by
        apply mul_le_mul (by linarith) (div_le_div_of_nonneg_right hPoly hDf.le)
          (by positivity) (by positivity)
      _ ≤ ((D ^ 2) ^ (n + 1) * ρ) * ((2 * D ^ n) * ((13 * 2 ^ n) / n.factorial)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hl.le
          (show 0 ≤ (2 * D ^ n) * ((13 * 2 ^ n) / n.factorial) by positivity)
      _ = _ := by
        rw [pow_succ, mul_pow, show (D ^ 3) ^ n = D ^ n * (D ^ 2) ^ n by
          rw [← mul_pow]; ring]
        ring
  calc
    _ ≤ ρ * ((C * W) * (D⁻¹) ^ n + (26 * D ^ 2) * ((2 * D ^ 3) ^ n / n.factorial)) := by
      convert add_le_add hFine hTail using 1
      ring
    _ < ρ * (1 / 12) := mul_lt_mul_of_pos_left (hN n (by omega)) hρ
    _ = ρ / 12 := by ring

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

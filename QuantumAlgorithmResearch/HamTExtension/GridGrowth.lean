module

public import QuantumAlgorithmResearch.HamTExtension.Obstruction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
-/

open Filter
open scoped Topology

namespace HamTExtension

public noncomputable section

/-- In the S198 degree and grid regime, the exponent grows linearly in log-precision. -/
theorem grid_query_growth {n J q : ℕ} {L σ a b C : ℝ}
    (hn : 0 < n) (hJ : n < J) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hlo : a*L^((σ+1)/2) ≤ n) (hhi : (n : ℝ) ≤ b*L^((σ+1)/2))
    (hgrid : (J : ℝ) ≤ C*L^σ)
    (hq : (2*(n : ℝ)+1)/(32*(2*(n : ℝ))^2*J)*Real.exp ((n : ℝ)*(n+1)/J) ≤ q) :
    Real.exp ((a^2/C)*L) / (128*b^2*C*L^(2*σ+1)) ≤ (q : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  let u := L^((σ+1)/2)
  let v := L^σ
  have hu : 0 < u := Real.rpow_pos_of_pos hL _
  have hv : 0 < v := Real.rpow_pos_of_pos hL _
  have hu₂ : u^2 = L^(σ+1) := by
    unfold u
    rw [pow_two, ← Real.rpow_add hL]
    congr 1
    ring
  have huL : u^2 = L*v := by
    rw [hu₂, add_comm, Real.rpow_add hL, Real.rpow_one]
  have hpow : u^2*v = L^(2*σ+1) := by
    unfold v
    rw [hu₂, ← Real.rpow_add hL]
    congr 1
    ring
  have hg : a^2/C*L ≤ (n : ℝ)*(n+1)/J := by
    apply (le_div_iff₀ hJ').mpr
    calc
      _ ≤ (a^2/C*L)*(C*v) := mul_le_mul_of_nonneg_left hgrid (by positivity)
      _ = (a*u)^2 := by rw [mul_pow, huL]; field_simp
      _ ≤ (n : ℝ)^2 := pow_le_pow_left₀ (by positivity) hlo 2
      _ ≤ _ := by nlinarith
  have hD : 32*(2*(n : ℝ))^2*J ≤ 128*b^2*C*L^(2*σ+1) := by
    have hn₂ := pow_le_pow_left₀ hn'.le hhi 2
    have h := mul_le_mul hn₂ hgrid hJ'.le (by positivity : 0 ≤ (b*u)^2)
    calc
      _ = 128 * ((n : ℝ)^2*J) := by ring
      _ ≤ 128 * ((b*u)^2*(C*v)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by rw [← hpow]; ring
  have hD' : 0 < 32*(2*(n : ℝ))^2*J := by positivity
  have hmul : 1/(128*b^2*C*L^(2*σ+1)) ≤ (2*(n : ℝ)+1)/(32*(2*(n : ℝ))^2*J) :=
    (one_div_le_one_div_of_le hD' hD).trans
      (div_le_div_of_nonneg_right (by linarith) hD'.le)
  rw [div_eq_inv_mul, ← one_div]
  exact (mul_le_mul hmul (Real.exp_le_exp.mpr hg) (Real.exp_pos _).le (by positivity)).trans hq

/-- Polynomial factors cannot absorb the S198 coarse-grid exponential in log-precision. -/
theorem eventually_exponential_queries (J n q : ℝ → ℕ) (σ a b C : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (h : ∀ᶠ L in atTop, 0 < n L ∧ n L < J L ∧
      a*L^((σ+1)/2) ≤ n L ∧ (n L : ℝ) ≤ b*L^((σ+1)/2) ∧ (J L : ℝ) ≤ C*L^σ ∧
      (2*(n L : ℝ)+1)/(32*(2*(n L : ℝ))^2*J L) *
        Real.exp ((n L : ℝ)*(n L+1)/J L) ≤ q L) :
    ∀ᶠ L in atTop, Real.exp (((a^2/C)/2)*L) ≤ (q L : ℝ) := by
  let c := (a^2/C)/2
  let K := 128*b^2*C
  have hc : 0 < c := by dsimp [c]; positivity
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*σ+1) c hc).const_mul K
  simp only [mul_zero] at ht
  have he : ∀ᶠ L in atTop, K*(L^(2*σ+1)*Real.exp (-c*L)) < 1 :=
    ht.eventually_lt_const zero_lt_one
  filter_upwards [h, he, eventually_gt_atTop (0 : ℝ)] with L hh heL hL
  obtain ⟨hn, hJ, hlo, hhi, hgrid, hq⟩ := hh
  have hmain := grid_query_growth hn hJ hL ha hb hC hlo hhi hgrid hq
  have hden : 0 < K*L^(2*σ+1) := by dsimp [K]; positivity
  have hdom : K*L^(2*σ+1) ≤ Real.exp (c*L) := by
    have hneg : -c*L = -(c*L) := by ring
    rw [hneg, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at heL
    exact heL.le
  change Real.exp (c*L) ≤ _
  apply le_trans _ hmain
  apply (le_div_iff₀ hden).mpr
  calc
    _ ≤ Real.exp (c*L) * Real.exp (c*L) := mul_le_mul_of_nonneg_left hdom (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [c]; ring

end

end HamTExtension

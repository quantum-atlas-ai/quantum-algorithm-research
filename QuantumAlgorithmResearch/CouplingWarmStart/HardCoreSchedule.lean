import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreTail
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option backward.isDefEq.respectTransparency false
/-!
# Explicit analytic update budgets for the actual hard-core coupling

This is a mathematical schedule, not a finite-bit logarithm compiler. The
underlying survival estimate is the actual shared graph update theorem. A
positive rate c=1-Delta*p is retained explicitly; no polynomial dependence on
a binary fugacity is asserted when c can be exponentially small.
-/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open scoped BigOperators
set_option autoImplicit false

/-- Number of calls for each of the two stages; real arithmetic is specification only. -/
noncomputable def hcStageBudget (n : ℕ) (rate ε : ℝ) : ℕ :=
  ⌈Real.log (4*(n : ℝ)/ε) / rate⌉₊

theorem hcStageBudget_tail (n : ℕ) (hn : 0 < n) (rate ε : ℝ)
    (hrate : 0 < rate) (hε : 0 < ε) :
    (n : ℝ) * Real.exp (-rate * (hcStageBudget n rate ε : ℝ)) ≤ ε/4 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hratio : 0 < 4*(n : ℝ)/ε := div_pos (by positivity) hε
  have hceil : Real.log (4*(n : ℝ)/ε) / rate ≤ (hcStageBudget n rate ε : ℝ) :=
    Nat.le_ceil _
  have hlog : Real.log (4*(n : ℝ)/ε) ≤ rate * (hcStageBudget n rate ε : ℝ) := by
    exact (div_le_iff₀ hrate).mp hceil |>.trans_eq (mul_comm _ _)
  have hexp : Real.exp (-rate * (hcStageBudget n rate ε : ℝ)) ≤
      Real.exp (-Real.log (4*(n : ℝ)/ε)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have heq : Real.exp (-Real.log (4*(n : ℝ)/ε)) = ε/(4*(n : ℝ)) := by
    rw [Real.exp_neg, Real.exp_log hratio]
    field_simp
  rw [heq] at hexp
  calc
    _ ≤ (n : ℝ) * (ε/(4*(n : ℝ))) := mul_le_mul_of_nonneg_left hexp hnR.le
    _ = ε/4 := by field_simp

/-- For a positive c, the actual graph coupling attains the requested tail
without taking a coupling-tail certificate as an algorithm input. -/
theorem hc_survival_at_budget {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n)
    (hc : 0 < 1-(Δ : ℝ)*p) (ε : ℝ) (hε : 0 < ε) (i j : Fin N) :
    survival (hcCoupling G e p)
      (hcStageBudget n ((1-(Δ : ℝ)*p)/(n : ℝ)) ε) i j ≤ ε/4 := by
  exact (hc_survival_exp G e Δ hdeg p hp hp1 hn _ i j).trans
    (hcStageBudget_tail n hn _ ε (div_pos hc (by exact_mod_cast hn)) hε)

/-- The two stages together use strictly fewer than the displayed real
budget. This counts actual classical/quantum updates, not their gate costs. -/
theorem hcStageBudget_two_stage_count (n : ℕ) (hn : 0 < n) (rate ε : ℝ)
    (hrate : 0 < rate) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((2 * hcStageBudget n rate ε : ℕ) : ℝ) <
      2 * Real.log (4*(n : ℝ)/ε) / rate + 2 := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hratio : 1 ≤ 4*(n : ℝ)/ε := (le_div_iff₀ hε).mpr (by nlinarith)
  have hnonneg : 0 ≤ Real.log (4*(n : ℝ)/ε) / rate :=
    div_nonneg (Real.log_nonneg hratio) hrate.le
  have h := Nat.ceil_lt_add_one hnonneg
  change (hcStageBudget n rate ε : ℝ) < Real.log (4*(n : ℝ)/ε) / rate + 1 at h
  calc
    ((2 * hcStageBudget n rate ε : ℕ) : ℝ) = 2 * (hcStageBudget n rate ε : ℝ) := by simp only [Nat.cast_mul, Nat.cast_ofNat]
    _ < 2 * (Real.log (4*(n : ℝ)/ε) / rate + 1) :=
      mul_lt_mul_of_pos_left h (by norm_num)
    _ = 2 * Real.log (4*(n : ℝ)/ε) / rate + 2 := by ring

end QuantumAlgorithmResearch.CouplingWarmStart

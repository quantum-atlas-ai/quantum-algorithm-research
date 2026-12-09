module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Exact padding, geometric scale selection, and interval separation for the resistance witnesses.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.SinglePairResistance

/-- A square expander base and its pendant budget realize every admissible padding size. -/
theorem exactPadding (n q : ℕ) (hq : 4 ≤ q) (hn : 16 * q ≤ n + 2) :
    ∃ f k p : ℕ, n + 2 = 5 * q + f ∧ 11 * q ≤ f ∧
      f = k * k + p ∧ 2 ≤ k ∧ q ≤ k * k ∧ p ≤ k * k := by
  let f := n + 2 - 5 * q
  let k := Nat.sqrt f
  have hf : n + 2 = 5 * q + f := by dsimp [f]; omega
  have hqf : 11 * q ≤ f := by omega
  have hk : 2 ≤ k := by
    change 2 ≤ Nat.sqrt f
    apply Nat.le_sqrt.mpr
    omega
  have hlo : k * k ≤ f := Nat.sqrt_le f
  have hhi : f ≤ k * k + k + k := Nat.sqrt_le_add f
  have hkk : k + k ≤ k * k := by
    have hm := Nat.mul_le_mul_right k hk
    omega
  exact ⟨f, k, f - k * k, hf, hqf, by omega, hk, by omega, by omega⟩

/-- Downward rounding a real size at least four to a positive power of four loses at most a factor four. -/
theorem powerFourCover (X : ℝ) (hX : 4 ≤ X) :
    ∃ a : ℕ, 1 ≤ a ∧ (4 : ℝ) ^ a ≤ X ∧ X / 4 < (4 : ℝ) ^ a := by
  let a := Nat.find (pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 4))
  have ha : X < (4 : ℝ) ^ a := Nat.find_spec
    (pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 4))
  have htwo : 2 ≤ a := by
    by_contra! h
    have hle : (4 : ℝ) ^ a ≤ (4 : ℝ) ^ 1 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hle
    linarith
  have hprev : (4 : ℝ) ^ (a - 1) ≤ X := by
    apply le_of_not_gt
    exact Nat.find_min
      (pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 4)) (by omega)
  refine ⟨a - 1, by omega, hprev, ?_⟩
  rw [show a = (a - 1) + 1 by omega, pow_succ] at ha
  exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr ha

/-- The padded witness gap strictly separates the two closed relative-error intervals. -/
theorem paddedWitnessSeparation (q ε R S : ℝ) (hq : 0 < q)
    (hε : 0 ≤ ε) (hacc : 16 * q ^ 2 * ε ≤ 1) (hR : R ≤ 2) (hS : S ≤ 2)
    (hgap : 9 / (32 * q ^ 2) ≤ R - S) :
    (1 + ε) * S < (1 - ε) * R := by
  have hsum : R + S ≤ 4 := by linarith
  have hwidth : ε * (R + S) ≤ 4 * ε := by
    simpa only [mul_comm ε 4] using mul_le_mul_of_nonneg_left hsum hε
  have hstrict : 4 * ε < 9 / (32 * q ^ 2) := by
    apply (lt_div_iff₀ (by positivity : 0 < 32 * q ^ 2)).mpr
    nlinarith
  nlinarith [hwidth.trans_lt (hstrict.trans_le hgap)]

/-- The constant-size fallback covers the entire requested coarse-accuracy interval. -/
theorem fallbackSeparation (ε : ℝ) (hε : ε ≤ 1 / 32) :
    (1 + ε) * ((7 : ℝ) / 4) < (1 - ε) * 2 := by
  linarith

end QuantumAlgorithmResearch.SinglePairResistance

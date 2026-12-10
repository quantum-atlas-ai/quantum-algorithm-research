module

public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Terminal occupation small-ball bounds

An iterated conditional small-ball estimate controls the mass of nested
events. A fifth-power sublevel bound is enough to sum the inverse fourth
moment envelope across dyadic shells.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- Iterating a uniform conditional mass bound over a sequence of nested
events bounds the mass after every number of windows. -/
public theorem iterated_window_mass_le_pow
    (mass : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q) (hzero : mass 0 ≤ 1)
    (hstep : ∀ n, mass (n + 1) ≤ q * mass n) (n : ℕ) :
    mass n ≤ q ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using hzero
  | succ n ih =>
      calc
        _ ≤ q * mass n := hstep n
        _ ≤ q * q ^ n := mul_le_mul_of_nonneg_left ih hq
        _ = _ := (pow_succ' q n).symm

/-- The normalized dyadic envelope of an inverse fourth moment is summable
when the sublevel mass decreases as the fifth power of the threshold. -/
public theorem inverse_fourth_dyadic_mass_envelope
    (mass : ℕ → ℝ) (hpos : ∀ k, 0 ≤ mass k)
    (hdecay : ∀ k, mass k ≤ (1 / 32 : ℝ) ^ k) :
    Summable (fun k => 16 * (16 : ℝ) ^ k * mass k) ∧
      (∑' k, 16 * (16 : ℝ) ^ k * mass k) ≤ 32 := by
  have hTerm (k : ℕ) : 16 * (16 : ℝ) ^ k * mass k ≤ 16 * (1 / 2 : ℝ) ^ k := by
    calc
      _ ≤ 16 * (16 : ℝ) ^ k * (1 / 32 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (hdecay k) (by positivity)
      _ = 16 * ((16 : ℝ) * (1 / 32 : ℝ)) ^ k := by rw [mul_pow, mul_assoc]
      _ = _ := by norm_num
  have hGeo : HasSum (fun k : ℕ => 16 * (1 / 2 : ℝ) ^ k) 32 := by
    have h := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    convert h.mul_left (16 : ℝ) using 1; norm_num
  have hSum : Summable (fun k => 16 * (16 : ℝ) ^ k * mass k) :=
    Summable.of_nonneg_of_le (fun k => by have := hpos k; positivity) hTerm hGeo.summable
  exact ⟨hSum, (hSum.tsum_le_tsum hTerm hGeo.summable).trans_eq hGeo.tsum_eq⟩

end QuantumAlgorithmResearch.NsdeWiener

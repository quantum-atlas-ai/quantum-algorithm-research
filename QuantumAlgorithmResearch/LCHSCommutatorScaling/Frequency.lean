import QuantumAlgorithmResearch.LCHSCommutatorScaling.ParameterModel
import Qatlib.Concepts.MonteCarloMean.PayoffRotation.RationalPayoffRotation
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! # Actual rational upper approximations of the physical frequency

The upper endpoint of the executed square-root bisection is always positive
in the oscillatory family. Its accuracy and a rational-only precision choice
are proved from that algorithm's interval invariant.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- The executable ceiling/logarithm precision supplies the requested dyadic scale. -/
theorem rational_precision_bits_bound (x : ℚ) :
    x ≤ (2 : ℚ) ^ rationalPrecisionBits x := by
  have hc : x ≤ (Nat.ceil x : ℚ) := Nat.le_ceil x
  have hp : Nat.ceil x ≤ 2 ^ rationalPrecisionBits x :=
    Nat.le_pow_clog (by norm_num) (Nat.ceil x)
  exact hc.trans (by exact_mod_cast hp)

/-- G23: the actual upper frequency, including a fully rational precision schedule. -/
theorem rational_frequency_actual_bounds_and_precision (a ω : ℚ)
    (ha : 0 < a) (haω : a < ω) :
    let q := rationalFrequencyRatio a ω
    let L := rationalFrequencyLower a ω
    let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
    0 < q ∧ q < 1 ∧ 0 < L ∧ 0 < ν ∧
    ν ^ 2 = (ω : ℝ) ^ 2 - (a : ℝ) ^ 2 ∧ (L : ℝ) ≤ ν ∧
    (∀ k : ℕ, ν ≤ (rationalFrequencyUpper a ω k : ℝ) ∧
      rationalFrequencyUpper a ω k ≤ ω ∧
      |(rationalFrequencyUpper a ω k : ℝ) - ν| ≤ (ω : ℝ) / (2 : ℝ) ^ k) ∧
    (∀ ε : ℚ, 0 < ε →
      |(rationalFrequencyUpper a ω (rationalPrecisionBits (ω / ε)) : ℝ) - ν| ≤
        (ε : ℝ)) := by
  let q := rationalFrequencyRatio a ω
  let L := rationalFrequencyLower a ω
  let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
  change 0 < q ∧ q < 1 ∧ 0 < L ∧ 0 < ν ∧
    ν ^ 2 = (ω : ℝ) ^ 2 - (a : ℝ) ^ 2 ∧ (L : ℝ) ≤ ν ∧
    (∀ k : ℕ, ν ≤ (rationalFrequencyUpper a ω k : ℝ) ∧
      rationalFrequencyUpper a ω k ≤ ω ∧
      |(rationalFrequencyUpper a ω k : ℝ) - ν| ≤ (ω : ℝ) / (2 : ℝ) ^ k) ∧
    (∀ ε : ℚ, 0 < ε →
      |(rationalFrequencyUpper a ω (rationalPrecisionBits (ω / ε)) : ℝ) - ν| ≤
        (ε : ℝ))
  have hω : 0 < ω := ha.trans haω
  have hr0 : 0 < a / ω := div_pos ha hω
  have hr1 : a / ω < 1 := (div_lt_one hω).mpr haω
  have hq0 : 0 < q := by
    exact sub_pos.mpr ((sq_lt_one_iff₀ hr0.le).mpr hr1)
  have hq1 : q < 1 := sub_lt_self 1 (sq_pos_of_pos hr0)
  have hgap : 0 < ω ^ 2 - a ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr haω) (add_pos hω ha)]
  have hL : 0 < L := div_pos hgap hω
  have hωR : 0 < (ω : ℝ) := by exact_mod_cast hω
  have hgapR : 0 < (ω : ℝ) ^ 2 - (a : ℝ) ^ 2 := by exact_mod_cast hgap
  have hq0R : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hν : 0 < ν := Real.sqrt_pos.mpr hgapR
  have hνsq : ν ^ 2 = (ω : ℝ) ^ 2 - (a : ℝ) ^ 2 := Real.sq_sqrt hgapR.le
  have hνleω : ν ≤ (ω : ℝ) := by nlinarith [sq_nonneg (a : ℝ)]
  have hLcast : (L : ℝ) = ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2) / (ω : ℝ) := by
    dsimp [L, rationalFrequencyLower]
    push_cast
    rfl
  have hLν : (L : ℝ) ≤ ν := by
    rw [hLcast]
    apply (div_le_iff₀ hωR).mpr
    nlinarith [mul_le_mul_of_nonneg_left hνleω hν.le]
  have hqcast : (q : ℝ) = 1 - ((a : ℝ) / (ω : ℝ)) ^ 2 := by
    dsimp [q, rationalFrequencyRatio]
    push_cast
    rfl
  have hfactor : (ω : ℝ) ^ 2 * (q : ℝ) = (ω : ℝ) ^ 2 - (a : ℝ) ^ 2 := by
    rw [hqcast]
    field_simp
  have hsqQ : (Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) := Real.sq_sqrt hq0R.le
  have hfrequency : ν = (ω : ℝ) * Real.sqrt (q : ℝ) := by
    apply (sq_eq_sq₀ hν.le (mul_nonneg hωR.le (Real.sqrt_nonneg _))).mp
    rw [mul_pow, hsqQ, hfactor]
    exact hνsq
  have hupper (k : ℕ) : ν ≤ (rationalFrequencyUpper a ω k : ℝ) ∧
      rationalFrequencyUpper a ω k ≤ ω ∧
      |(rationalFrequencyUpper a ω k : ℝ) - ν| ≤ (ω : ℝ) / (2 : ℝ) ^ k := by
    obtain ⟨hl0, hlu, hu1, hlsq, hqusq, hw, _, _⟩ :=
      rational_sqrt_bracket_actual_interval_and_comparisons q k hq0.le hq1.le
    let l := (rationalSqrtBracket q k).1
    let u := (rationalSqrtBracket q k).2.1
    have hl0R : 0 ≤ (l : ℝ) := by exact_mod_cast hl0
    have hu0R : 0 ≤ (u : ℝ) := by exact_mod_cast hl0.trans hlu
    have hlsqR : (l : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast hlsq
    have hqusqR : (q : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast hqusq
    have hwidth : (u : ℝ) - (l : ℝ) = 1 / (2 : ℝ) ^ k := by
      have hh := congrArg (fun x : ℚ => (x : ℝ)) hw
      push_cast at hh
      exact hh
    have hls : (l : ℝ) ≤ Real.sqrt (q : ℝ) := by
      nlinarith [Real.sqrt_nonneg (q : ℝ)]
    have hsu : Real.sqrt (q : ℝ) ≤ (u : ℝ) := by
      nlinarith [Real.sqrt_nonneg (q : ℝ)]
    have hcast : (rationalFrequencyUpper a ω k : ℝ) = (ω : ℝ) * (u : ℝ) := by
      simp only [rationalFrequencyUpper, Rat.cast_mul]
      rfl
    have horder : ν ≤ (rationalFrequencyUpper a ω k : ℝ) := by
      rw [hfrequency, hcast]
      exact mul_le_mul_of_nonneg_left hsu hωR.le
    refine ⟨horder, ?_, ?_⟩
    · change ω * u ≤ ω
      exact (mul_le_mul_of_nonneg_left hu1 hω.le).trans_eq (mul_one ω)
    · rw [abs_of_nonneg (sub_nonneg.mpr horder), hcast, hfrequency]
      calc
        (ω : ℝ) * (u : ℝ) - (ω : ℝ) * Real.sqrt (q : ℝ) =
            (ω : ℝ) * ((u : ℝ) - Real.sqrt (q : ℝ)) := by ring
        _ ≤ (ω : ℝ) * ((u : ℝ) - (l : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hωR.le
        _ = (ω : ℝ) / (2 : ℝ) ^ k := by rw [hwidth]; ring
  refine ⟨hq0, hq1, hL, hν, hνsq, hLν, hupper, ?_⟩
  intro ε hε
  let k := rationalPrecisionBits (ω / ε)
  have hscale : ω / ε ≤ (2 : ℚ) ^ k := rational_precision_bits_bound (ω / ε)
  have hbudget : ω / (2 : ℚ) ^ k ≤ ε := by
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ k)).mpr
    have hh := (div_le_iff₀ hε).mp hscale
    nlinarith
  have hbudgetR : (ω : ℝ) / (2 : ℝ) ^ k ≤ (ε : ℝ) := by exact_mod_cast hbudget
  exact (hupper k).2.2.trans hbudgetR

end QuantumAlgorithmResearch.LCHSCommutatorScaling

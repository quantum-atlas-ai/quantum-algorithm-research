import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFrequencies
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SymbolGreenData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Actual frequency guards for the periodic Q1 coarse denominator

Jordan's sine inequality, applied to the actual integer frequency or its
reflection, gives a uniform lower bound before any numerical approximation.
The nonzero-mode condition is an exact frequency-label test. These inequalities
supply a necessary guard for later finite-precision arithmetic; they do not
assert a bit-cost bound or a quantum implementation.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

/-- Every nonconstant coarse frequency has sine at least `2/N`, including
frequencies whose natural representative lies in the upper half-period. -/
theorem q1_frequency_sin_lower (N : ℕ) [NeZero N] (k : Fin N) (hk : k ≠ 0) :
    2 / (N : ℝ) ≤ Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  have hkval : k.val ≠ 0 := by
    intro h
    apply hk
    apply Fin.ext
    simpa using h
  have hk1 : (1 : ℝ) ≤ k.val := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hkval)
  have hkN : (k.val : ℝ) + 1 ≤ N := by
    have h : k.val + 1 ≤ N := by omega
    exact_mod_cast h
  let θ : ℝ := Real.pi * (k.val : ℝ) / (N : ℝ)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθπ : θ ≤ Real.pi := by
    dsimp [θ]
    apply (div_le_iff₀ hN).2
    exact mul_le_mul_of_nonneg_left (by linarith : (k.val : ℝ) ≤ N) Real.pi_pos.le
  change 2 / (N : ℝ) ≤ Real.sin θ
  by_cases hh : θ ≤ Real.pi / 2
  · have hj := Real.mul_le_sin hθ0 hh
    have he : 2 / Real.pi * θ = 2 * (k.val : ℝ) / (N : ℝ) := by
      dsimp [θ]
      field_simp [Real.pi_ne_zero, hN.ne']
    rw [he] at hj
    exact (div_le_div_of_nonneg_right (by linarith : (2 : ℝ) ≤ 2 * k.val) hN.le).trans hj
  · have hψ0 : 0 ≤ Real.pi - θ := sub_nonneg.mpr hθπ
    have hψh : Real.pi - θ ≤ Real.pi / 2 := by linarith
    have hj := Real.mul_le_sin hψ0 hψh
    rw [Real.sin_pi_sub] at hj
    have he : 2 / Real.pi * (Real.pi - θ) =
        2 * ((N : ℝ) - (k.val : ℝ)) / (N : ℝ) := by
      dsimp [θ]
      field_simp [Real.pi_ne_zero, hN.ne']
    rw [he] at hj
    exact (div_le_div_of_nonneg_right
      (by linarith : (2 : ℝ) ≤ 2 * ((N : ℝ) - k.val)) hN.le).trans hj

/-- The true one-dimensional coarse symbol has the `4/N^2` lower bound.
Its small denominator is controlled by the actual frequency, not a promise. -/
theorem q1_frequency_t_lower (N : ℕ) [NeZero N] (k : Fin N) (hk : k ≠ 0) :
    4 / (N : ℝ) ^ 2 ≤
      3 * (1 - (q1AliasCos N k) ^ 2) / (1 + 2 * (q1AliasCos N k) ^ 2) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  let θ : ℝ := Real.pi * (k.val : ℝ) / (N : ℝ)
  have hs : 2 / (N : ℝ) ≤ Real.sin θ := q1_frequency_sin_lower N k hk
  have hs0 : 0 ≤ Real.sin θ := (by positivity : (0 : ℝ) ≤ 2 / N).trans hs
  have hs2 : (2 / (N : ℝ)) ^ 2 ≤ (Real.sin θ) ^ 2 := by
    simpa only [pow_two] using
      (mul_le_mul hs hs (by positivity : (0 : ℝ) ≤ 2 / N) hs0)
  have hsq : 4 / (N : ℝ) ^ 2 ≤ (Real.sin θ) ^ 2 := by
    norm_num [div_pow] at hs2
    exact hs2
  have hid : (Real.sin θ) ^ 2 = 1 - (q1AliasCos N k) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq θ
    change (Real.sin θ) ^ 2 + (q1AliasCos N k) ^ 2 = 1 at h
    linarith
  have ht : 1 - (q1AliasCos N k) ^ 2 ≤
      3 * (1 - (q1AliasCos N k) ^ 2) / (1 + 2 * (q1AliasCos N k) ^ 2) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * (q1AliasCos N k) ^ 2)).2
    nlinarith [sq_nonneg (1 - (q1AliasCos N k) ^ 2)]
  rw [hid] at hsq
  exact hsq.trans ht

/-- On every nonzero coarse tensor label, the same actual coarse denominator
is at least `16 h^2`, where the fine-grid width is `h = 1/(2N)`. -/
theorem q1_frequency_coarse_gap (N : ℕ) [NeZero N] (k l : Fin N)
    (hne : (k, l) ≠ (0, 0)) :
    16 * (1 / ((2 * N : ℕ) : ℝ)) ^ 2 ≤
      q1SymbolCoarseValue (q1AliasCos N k) (q1AliasCos N l) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hscale : 16 * (1 / ((2 * N : ℕ) : ℝ)) ^ 2 = 4 / (N : ℝ) ^ 2 := by
    push_cast
    field_simp [hN]
    ring
  have ht0 (j : Fin N) :
      0 ≤ 3 * (1 - (q1AliasCos N j) ^ 2) / (1 + 2 * (q1AliasCos N j) ^ 2) := by
    by_cases hj : j = 0
    · simp [hj, q1AliasCos]
    · exact (by positivity : (0 : ℝ) ≤ 4 / (N : ℝ) ^ 2).trans
        (q1_frequency_t_lower N j hj)
  have hsplit : k ≠ 0 ∨ l ≠ 0 := by
    by_cases hk : k = 0
    · right
      intro hl
      exact hne (Prod.ext hk hl)
    · exact Or.inl hk
  rw [hscale]
  unfold q1SymbolCoarseValue
  rcases hsplit with hk | hl
  · linarith [q1_frequency_t_lower N k hk, ht0 l]
  · linarith [q1_frequency_t_lower N l hl, ht0 k]

end QuantumAlgorithmResearch.RitzQuantumAccess

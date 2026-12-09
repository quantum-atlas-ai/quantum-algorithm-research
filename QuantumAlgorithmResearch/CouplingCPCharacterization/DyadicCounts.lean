import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCountsBins
/-! # Actual rational counts, their four intervals, and numerical accuracy -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000

def rationalPair (p : ℚ) (b : ℕ) (negativeC negativeS : Bool) : ℤ × ℤ :=
  let half := 2 ^ b / 2
  parityRepair (signedCount negativeC (rootCount half (1 - p)))
    (signedCount negativeS (rootCount half p))

def rationalE0 (p : ℚ) (b : ℕ) (negativeC negativeS : Bool) : ℕ :=
  let uv := rationalPair p b negativeC negativeS
  countBin0 (2 ^ b) uv.1 uv.2

def rationalE1 (p : ℚ) (b : ℕ) (negativeC negativeS : Bool) : ℕ :=
  let uv := rationalPair p b negativeC negativeS
  countBin0 (2 ^ b) uv.1 uv.2 + countBin1 (2 ^ b) uv.1 uv.2

def rationalE2 (p : ℚ) (b : ℕ) (negativeC negativeS : Bool) : ℕ :=
  let uv := rationalPair p b negativeC negativeS
  countBin0 (2 ^ b) uv.1 uv.2 + countBin1 (2 ^ b) uv.1 uv.2 + countBin2 uv.2

theorem half_twice (b : ℕ) (hb : 1 ≤ b) : (2 ^ b / 2) * 2 = 2 ^ b := by
  cases b with
  | zero => omega
  | succ b => simp [pow_succ]

theorem dyadic_scale_even (b : ℕ) (hb : 1 ≤ b) : 2 ^ b % 2 = 0 := by
  have h := half_twice b hb
  omega

theorem rationalPair_even (p : ℚ) (b : ℕ) (negativeC negativeS : Bool) :
    ((rationalPair p b negativeC negativeS).1 + (rationalPair p b negativeC negativeS).2) % 2 = 0 :=
  parityRepair_even _ _

theorem rationalPair_abs_le (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (b : ℕ) (hb : 1 ≤ b) (negativeC negativeS : Bool) :
    (rationalPair p b negativeC negativeS).1.natAbs +
      (rationalPair p b negativeC negativeS).2.natAbs ≤ 2 ^ b := by
  have h := parityRepair_abs_le
    (signedCount negativeC (rootCount (2 ^ b / 2) (1 - p)))
    (signedCount negativeS (rootCount (2 ^ b / 2) p))
  rw [signedCount_natAbs, signedCount_natAbs] at h
  have h₀ := rootCount_le_half (2 ^ b / 2) (1 - p) (by linarith) (by linarith)
  have h₁ := rootCount_le_half (2 ^ b / 2) p hp hp1
  have h₂ := half_twice b hb
  change _ ≤ _ at h
  change _ ≤ _
  exact h.trans (by omega)

theorem rational_endpoints (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (b : ℕ) (hb : 1 ≤ b) (negativeC negativeS : Bool) :
    rationalE0 p b negativeC negativeS ≤ rationalE1 p b negativeC negativeS ∧
      rationalE1 p b negativeC negativeS ≤ rationalE2 p b negativeC negativeS ∧
      rationalE2 p b negativeC negativeS ≤ 2 ^ b := by
  have hs := countBins_sum (2 ^ b) (rationalPair p b negativeC negativeS).1
    (rationalPair p b negativeC negativeS).2 (dyadic_scale_even b hb)
    (rationalPair_abs_le p hp hp1 b hb negativeC negativeS)
    (rationalPair_even p b negativeC negativeS)
  dsimp only [rationalE0, rationalE1, rationalE2]
  omega

theorem rational_target_unit_circle (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (negativeC negativeS : Bool) :
    signedRoot negativeC (1 - p) ^ 2 + signedRoot negativeS p ^ 2 = 1 := by
  rw [signedRoot_sq negativeC (1 - p) (by linarith), signedRoot_sq negativeS p hp]
  push_cast
  ring

theorem rationalPair_accuracy (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (b : ℕ) (hb : 1 ≤ b) (negativeC negativeS : Bool) :
    (((rationalPair p b negativeC negativeS).1 : ℝ) / ((2 ^ b : ℕ) : ℝ) -
        signedRoot negativeC (1 - p) / 2) ^ 2 +
      (((rationalPair p b negativeC negativeS).2 : ℝ) / ((2 ^ b : ℕ) : ℝ) -
        signedRoot negativeS p / 2) ^ 2 < 5 / (((2 ^ b : ℕ) : ℝ) ^ 2) := by
  have h := parityRepair_error
    (signedCount negativeC (rootCount (2 ^ b / 2) (1 - p)))
    (signedCount negativeS (rootCount (2 ^ b / 2) p))
    ((2 ^ b / 2 : ℕ) * signedRoot negativeC (1 - p))
    ((2 ^ b / 2 : ℕ) * signedRoot negativeS p)
    (signedCount_error (2 ^ b / 2) (1 - p) (by linarith) negativeC)
    (signedCount_error (2 ^ b / 2) p hp negativeS)
  have hhalf : ((2 ^ b / 2 : ℕ) : ℝ) = ((2 ^ b : ℕ) : ℝ) / 2 := by
    have hh : ((2 ^ b / 2 : ℕ) : ℝ) * 2 = ((2 ^ b : ℕ) : ℝ) := by
      exact_mod_cast half_twice b hb
    linarith
  have hK : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
  apply (lt_div_iff₀ (sq_pos_of_pos hK)).mpr
  change (((rationalPair p b negativeC negativeS).1 : ℝ) -
      ((2 ^ b / 2 : ℕ) : ℝ) * signedRoot negativeC (1 - p)) ^ 2 +
    (((rationalPair p b negativeC negativeS).2 : ℝ) -
      ((2 ^ b / 2 : ℕ) : ℝ) * signedRoot negativeS p) ^ 2 < 5 at h
  rw [hhalf] at h
  convert h using 1
  field_simp

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

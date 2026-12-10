module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeDecaySelector

@[expose] public section

/-! Finite integer-root segment selection from rational thresholds.
The result is the least positive segment count satisfying the power test. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace TrotterLongRangeResearch

def leastPositivePowerThreshold (threshold : ℚ) (p : ℕ) : ℕ :=
  Nat.nthRoot p (max 1 ⌈threshold⌉₊-1)+1

theorem leastPositivePowerThreshold_pos (threshold : ℚ) (p : ℕ) :
    0 < leastPositivePowerThreshold threshold p := Nat.succ_pos _

theorem leastPositivePowerThreshold_sound (threshold : ℚ) (p : ℕ) (hp : 0 < p) :
    threshold ≤ (leastPositivePowerThreshold threshold p : ℚ)^p := by
  let n := max 1 ⌈threshold⌉₊
  have hn : 1 ≤ n := Nat.le_max_left _ _
  have hr : n-1 < (Nat.nthRoot p (n-1)+1)^p :=
    Nat.lt_pow_nthRoot_add_one (Nat.ne_of_gt hp) _
  have hnr : n ≤ (leastPositivePowerThreshold threshold p)^p := by
    change n ≤ (Nat.nthRoot p (n-1)+1)^p
    omega
  have hceil : threshold ≤ (n : ℚ) :=
    (Nat.le_ceil threshold).trans (by exact_mod_cast (Nat.le_max_right 1 ⌈threshold⌉₊))
  exact hceil.trans (by exact_mod_cast hnr)

theorem leastPositivePowerThreshold_minimal (threshold : ℚ) (p r : ℕ)
    (hp : 0 < p) (hr : 0 < r) (hsafe : threshold ≤ (r : ℚ)^p) :
    leastPositivePowerThreshold threshold p ≤ r := by
  have hceil : ⌈threshold⌉₊ ≤ r^p :=
    Nat.ceil_le.mpr (by exact_mod_cast hsafe)
  have hpow : 0 < r^p := pow_pos hr _
  have hn : max 1 ⌈threshold⌉₊ ≤ r^p := by omega
  have hroot : Nat.nthRoot p (max 1 ⌈threshold⌉₊-1) < r :=
    (Nat.nthRoot_lt_iff (Nat.ne_of_gt hp)).mpr (by omega)
  exact hroot

/-- The allocated delta/3 formula budget follows from the implemented integer choice. -/
theorem selected_formula_budget (numerator delta : ℚ) (hdelta : 0 < delta)
    (p : ℕ) (hp : 0 < p) :
    numerator/(leastPositivePowerThreshold (3*numerator/delta) p : ℚ)^p ≤ delta/3 := by
  have h := leastPositivePowerThreshold_sound (3*numerator/delta) p hp
  have hmul := (div_le_iff₀ hdelta).mp h
  have hpos : 0 < (leastPositivePowerThreshold (3*numerator/delta) p : ℚ)^p := by
    exact pow_pos (by exact_mod_cast leastPositivePowerThreshold_pos (3*numerator/delta) p) _
  apply (div_le_iff₀ hpos).mpr
  nlinarith

#print axioms leastPositivePowerThreshold
#print axioms leastPositivePowerThreshold_pos
#print axioms leastPositivePowerThreshold_sound
#print axioms leastPositivePowerThreshold_minimal
#print axioms selected_formula_budget
end TrotterLongRangeResearch

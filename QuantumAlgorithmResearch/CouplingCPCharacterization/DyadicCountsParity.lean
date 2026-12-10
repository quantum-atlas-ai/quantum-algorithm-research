import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCountsRoot
/-! # The actual signed, one-coordinate parity repair of the compiler -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2000000

def towardZero (u : ℤ) : ℤ := if 0 < u then u - 1 else u + 1

def parityRepair (u v : ℤ) : ℤ × ℤ :=
  if (u + v) % 2 = 0 then (u, v)
  else if u ≠ 0 then (towardZero u, v) else (u, towardZero v)

theorem parityRepair_even (u v : ℤ) :
    ((parityRepair u v).1 + (parityRepair u v).2) % 2 = 0 := by
  unfold parityRepair towardZero
  split_ifs <;> simp_all <;> omega

theorem towardZero_abs (u : ℤ) (hu : u ≠ 0) :
    (towardZero u).natAbs + 1 = u.natAbs := by
  by_cases h : 0 < u
  · have h₁ := Int.natAbs_of_nonneg (show 0 ≤ u - 1 by omega)
    have h₂ := Int.natAbs_of_nonneg (show 0 ≤ u by omega)
    simp only [towardZero, if_pos h]
    omega
  · have h₁ := Int.natAbs_of_nonneg (show 0 ≤ -(u + 1) by omega)
    have h₂ := Int.natAbs_of_nonneg (show 0 ≤ -u by omega)
    simp only [Int.natAbs_neg] at h₁ h₂
    simp only [towardZero, if_neg h]
    omega

theorem parityRepair_abs_le (u v : ℤ) :
    (parityRepair u v).1.natAbs + (parityRepair u v).2.natAbs ≤ u.natAbs + v.natAbs := by
  unfold parityRepair
  split_ifs with he hu
  · exact le_rfl
  · have h := towardZero_abs u hu
    omega
  · have hv : v ≠ 0 := by intro hv; simp_all
    have h := towardZero_abs v hv
    omega

theorem towardZero_distance (u : ℤ) : |(towardZero u : ℝ) - (u : ℝ)| = 1 := by
  unfold towardZero
  split_ifs <;> push_cast <;> ring_nf <;> norm_num

private theorem towardZero_error (u : ℤ) (x : ℝ) (h : |(u : ℝ) - x| < 1) :
    |(towardZero u : ℝ) - x| < 2 := by
  calc
    _ = |((towardZero u : ℝ) - (u : ℝ)) + ((u : ℝ) - x)| := by congr 1; ring
    _ ≤ |(towardZero u : ℝ) - (u : ℝ)| + |(u : ℝ) - x| := abs_add_le _ _
    _ < 2 := by rw [towardZero_distance]; linarith

private theorem square_lt (x d : ℝ) (hd : 0 ≤ d) (h : |x| < d) : x ^ 2 < d ^ 2 := by
  simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg x) hd).mpr h

/-- Exactly one coordinate can move by one. Both raw strict errors are
proved by the actual quotient/isqrt, rather than supplied output data. -/
theorem parityRepair_error (u v : ℤ) (x y : ℝ)
    (hu : |(u : ℝ) - x| < 1) (hv : |(v : ℝ) - y| < 1) :
    ((parityRepair u v).1 - x) ^ 2 + ((parityRepair u v).2 - y) ^ 2 < 5 := by
  have hu1 := square_lt _ 1 (by norm_num) hu
  have hv1 := square_lt _ 1 (by norm_num) hv
  have hu2 := square_lt _ 2 (by norm_num) (towardZero_error u x hu)
  have hv2 := square_lt _ 2 (by norm_num) (towardZero_error v y hv)
  unfold parityRepair
  split_ifs <;> nlinarith

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

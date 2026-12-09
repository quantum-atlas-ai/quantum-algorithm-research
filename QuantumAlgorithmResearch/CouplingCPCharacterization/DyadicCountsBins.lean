import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCountsParity
/-! # Nonnegative bins from the actual signed parity-repaired counts

Signed differences are taken after casting; natural subtraction only forms
interval sizes and the proved nonnegative slack.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2000000

def countSlack (K : ℕ) (u v : ℤ) : ℕ := K - u.natAbs - v.natAbs

def countBin0 (K : ℕ) (u v : ℤ) : ℕ := u.toNat + countSlack K u v / 2
def countBin1 (K : ℕ) (u v : ℤ) : ℕ := (-u).toNat + countSlack K u v / 2
def countBin2 (v : ℤ) : ℕ := v.toNat
def countBin3 (v : ℤ) : ℕ := (-v).toNat

private theorem int_parts (u : ℤ) : u.toNat + (-u).toNat = u.natAbs := by
  have h := Int.natCast_natAbs u
  have ht := Int.toNat_sub_toNat_neg u
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu] at h
    have hz : (-u).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    omega
  · rw [abs_of_neg (by omega)] at h
    have hz : u.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    omega

private theorem abs_parity (u : ℤ) : (u.natAbs : ℤ) % 2 = u % 2 := by
  rw [Int.natCast_natAbs]
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg (by omega)]
    omega

theorem countSlack_even (K : ℕ) (u v : ℤ) (hK : K % 2 = 0)
    (habs : u.natAbs + v.natAbs ≤ K) (he : (u + v) % 2 = 0) :
    countSlack K u v % 2 = 0 := by
  have hu := abs_parity u
  have hv := abs_parity v
  unfold countSlack
  omega

theorem countBins_sum (K : ℕ) (u v : ℤ) (hK : K % 2 = 0)
    (habs : u.natAbs + v.natAbs ≤ K) (he : (u + v) % 2 = 0) :
    countBin0 K u v + countBin1 K u v + countBin2 v + countBin3 v = K := by
  have h₀ := int_parts u
  have h₁ := int_parts v
  have hs := countSlack_even K u v hK habs he
  unfold countBin0 countBin1 countBin2 countBin3
  unfold countSlack at *
  omega

theorem countBins_signed_real (K : ℕ) (u v : ℤ) :
    (countBin0 K u v : ℝ) - (countBin1 K u v : ℝ) = (u : ℝ) ∧
      (countBin2 v : ℝ) - (countBin3 v : ℝ) = (v : ℝ) := by
  have hu : (u.toNat : ℝ) - ((-u).toNat : ℝ) = (u : ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg u
  have hv : (v.toNat : ℝ) - ((-v).toNat : ℝ) = (v : ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg v
  simp only [countBin0, countBin1, countBin2, countBin3, Nat.cast_add]
  constructor <;> linarith

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

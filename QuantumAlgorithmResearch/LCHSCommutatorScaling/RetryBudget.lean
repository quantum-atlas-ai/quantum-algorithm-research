import QuantumAlgorithmResearch.LCHSCommutatorScaling.Frequency
import Mathlib.Data.Nat.Size
/-! # Executable retry fuel from a rational failure tolerance

Eight trials reduce the conservative failure bound by at least one half.
The computed binary precision therefore determines a finite retry budget.
This arithmetic theorem must be connected to the actual trial and its receipts.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- G33: the actual ceiling/logarithm fuel attains the requested failure bound,
with a sharp dyadic bracket and an input-denominator bit-width upper bound. -/
theorem rational_retry_fuel_bounds (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    let b := rationalPrecisionBits (1 / ζ)
    let fuel := rationalRetryFuel ζ
    fuel = 8 * Nat.clog 2 (Nat.ceil (1 / ζ)) ∧
    0 < fuel ∧ 1 / ζ ≤ (2 : ℚ) ^ b ∧ (2 : ℚ) ^ b < 2 / ζ ∧
    fuel ≤ 8 * ζ.den.size ∧ (7 / 8 : ℝ) ^ fuel ≤ (ζ : ℝ) := by
  let b := rationalPrecisionBits (1 / ζ)
  let X := Nat.ceil (1 / ζ)
  have hinv : (1 : ℚ) < 1 / ζ :=
    (lt_div_iff₀ hζ).mpr (by simpa only [one_mul] using hζ1)
  have hX : 1 < X := Nat.lt_ceil.mpr hinv
  have hb : 0 < b := Nat.clog_pos (by decide) hX
  have hlo : 1 / ζ ≤ (2 : ℚ) ^ b := rational_precision_bits_bound _
  have hpred : (2 : ℕ) ^ b.pred < X := Nat.pow_pred_clog_lt_self (by decide) hX
  have hpredq : (2 : ℚ) ^ b.pred < 1 / ζ := by
    have hh : (((2 : ℕ) ^ b.pred : ℕ) : ℚ) < 1 / ζ := Nat.lt_ceil.mp hpred
    exact_mod_cast hh
  have hhi : (2 : ℚ) ^ b < 2 / ζ := by
    calc
      (2 : ℚ) ^ b = (2 : ℚ) ^ (b.pred + 1) := by
        exact congrArg (fun n : ℕ => (2 : ℚ) ^ n)
          (Nat.succ_pred_eq_of_pos hb).symm
      _ = (2 : ℚ) ^ b.pred * 2 := pow_succ _ _
      _ < (1 / ζ) * 2 := mul_lt_mul_of_pos_right hpredq (by norm_num)
      _ = 2 / ζ := by ring
  have hnumpos : (0 : ℤ) < ζ.num := Rat.num_pos.mpr hζ
  have hnum : (1 : ℚ) ≤ (ζ.num : ℚ) := by
    exact_mod_cast (show (1 : ℤ) ≤ ζ.num by omega)
  have hden : (0 : ℚ) < ζ.den := by exact_mod_cast ζ.den_pos
  have hζden : ζ * (ζ.den : ℚ) = (ζ.num : ℚ) := by
    calc
      ζ * (ζ.den : ℚ) = ((ζ.num : ℚ) / (ζ.den : ℚ)) * (ζ.den : ℚ) := by
        rw [Rat.num_div_den]
      _ = _ := div_mul_cancel₀ _ hden.ne'
  have hinvden : 1 / ζ ≤ (ζ.den : ℚ) := by
    apply (div_le_iff₀ hζ).mpr
    rw [mul_comm, hζden]
    exact hnum
  have hceil : X ≤ ζ.den := Nat.ceil_le.mpr hinvden
  have hbden : b ≤ ζ.den.size :=
    Nat.clog_le_of_le_pow (hceil.trans (Nat.lt_size_self ζ.den).le)
  have hζR : (0 : ℝ) < (ζ : ℝ) := by exact_mod_cast hζ
  have hloR : 1 / (ζ : ℝ) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast hlo
  have hhalf : (1 / 2 : ℝ) ^ b ≤ (ζ : ℝ) := by
    rw [div_pow, one_pow]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ b)).mpr
    have hh := (div_le_iff₀ hζR).mp hloR
    nlinarith
  have hdecay : (7 / 8 : ℝ) ^ rationalRetryFuel ζ ≤ (ζ : ℝ) := by
    calc
      (7 / 8 : ℝ) ^ rationalRetryFuel ζ = ((7 / 8 : ℝ) ^ 8) ^ b := by
        change (7 / 8 : ℝ) ^ (8 * b) = _
        rw [pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ b :=
        pow_le_pow_left₀ (by positivity) (by norm_num : (7 / 8 : ℝ) ^ 8 ≤ 1 / 2) b
      _ ≤ (ζ : ℝ) := hhalf
  exact ⟨rfl, Nat.mul_pos (by decide) hb, hlo, hhi, Nat.mul_le_mul_left 8 hbden, hdecay⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling

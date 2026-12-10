import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
/-! A total stored-fraction accuracy is mapped to a dyadic reciprocal. This is
an alternative finer accuracy, not the original code word at the input value. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicAccuracyData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def inverse (z : Frac) := inv z
def exponent (z : Frac) := ClogCeilData.target (inverse z)
def denominator (z : Frac) := 2*2^(exponent z)

theorem denominator_pos (z : Frac) : 0<denominator z := by
 unfold denominator
 positivity

theorem exponent_le_length (z : Frac) : exponent z ≤ (RedundantGridTable.encode (inverse z)).length :=
 ClogCeilData.target_le_length (inverse z)

theorem inverse_le_power (z : Frac) : value (inverse z) ≤ (2:ℚ)^(exponent z) :=
 (ClogCeilData.target_le_iff (inverse z) (exponent z)).1 le_rfl

theorem finer (z : Frac) (hz : 0<value z) :
 (0:ℚ)<1/(denominator z:ℚ) ∧ 1/(denominator z:ℚ) ≤ value z := by
 have hd : (0:ℚ)<denominator z := by exact_mod_cast denominator_pos z
 have hp := inverse_le_power z
 rw [inverse,value_inv] at hp
 have hm : 1/value z ≤ (denominator z:ℚ) := by
  simp only [denominator,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,one_div] at hp ⊢
  nlinarith [show (0:ℚ) ≤ (2:ℚ)^(exponent z) by positivity]
 constructor
 · positivity
 · exact (div_le_iff₀ hd).2 (by
    have hh := (div_le_iff₀ hz).1 hm
    nlinarith)

/-- The numerical denominator grows by at most a constant factor over the
reciprocal target; this does not assert equality of the two gate words. -/
theorem denominator_le (z : Frac) (hz : 0<value z) (hz1 : value z ≤ 1) :
 (denominator z:ℚ) ≤ 4/value z := by
 cases ht : exponent z with
 | zero =>
  simp only [denominator,ht,pow_zero,Nat.mul_one,Nat.cast_ofNat]
  exact (le_div_iff₀ hz).2 (by nlinarith)
 | succ k =>
  have hn : ¬exponent z ≤ k := by omega
  have hp : (2:ℚ)^k < value (inverse z) :=
   lt_of_not_ge (fun h => hn ((ClogCeilData.target_le_iff (inverse z) k).2 h))
  rw [inverse,value_inv] at hp
  simp only [denominator,ht,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,pow_succ]
  rw [div_eq_mul_inv]
  nlinarith

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicAccuracyData

import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialReduction
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Gcd
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Reduction
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormGcd
open QuantumAlgorithmResearch.MultivarNorm

example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitGcd [] [] = ⟨[],0,0⟩ := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitGcd (48 : ℕ).bits (18 : ℕ).bits).bits = 6 := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitGcd (18 : ℕ).bits (48 : ℕ).bits).bits = 6 := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitGcd [] [true,false,false]).bits = 1 := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitGcd [true,false,false] [false,false] = ⟨[true,false,false],0,2⟩ := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitGcd (89 : ℕ).bits (55 : ℕ).bits).bits = 1 := by decide

-- Proven-safe truncation includes noncanonical high zero bits.
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (([true,true,false,false] : List Bool).take 2) = 3 := by decide
example (xs : List Bool) (w : ℕ) (h : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs < 2^w) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (xs.take w) = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_take_exact xs w h

example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitGcd (2^256 : ℕ).bits (2^255 : ℕ).bits).divisions ≤ 514 := by
  have h := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_gcd (2^256 : ℕ).bits (2^255 : ℕ).bits).2.2.1
  simpa only [Nat.size_eq_bits_len,Nat.size_pow,
    show max (256+1) (255+1) = 257 by decide,
    show 2*257 = 514 by decide] using h

example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReduceFraction 48 18).1 = (8,3) := by decide
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReduceFraction 0 7).1 = (0,1) := by decide
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReduceFraction 7 7).1 = (1,1) := by decide
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReduceFraction 7 11).1 = (7,11) := by decide

-- Huge shared factors are removed by the all-input theorem, without a proof-budget increase.
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReduceFraction (3*2^128) (2*2^128)).1 = (3,2) := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduce_fraction _ _ (by positivity)).1,Nat.gcd_mul_right]
  norm_num

example (a d : ℕ) (hd : 0 < d) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReducedRat a d hd).1 = mkRat (a : ℤ) d := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduced_rat a d hd

example : (binomialRawFractionGrid 6 4 (by decide)).1 = 3 := by decide
example : (binomialRawFractionGrid 0 7 (by decide)).1 = 1 := by decide
example : (binomialRawFractionGrid 10 5 (by decide)).1 = 3 := by decide
example : (binomialRawFractionGrid 1 1000 (by decide)).1 = 2 := by
  rw [(binomial_raw_fraction_grid _ _ (by decide)).1]
  have h : ⌈(1 : ℚ)/1000⌉₊ = 1 := by
    apply (Nat.ceil_eq_iff (by decide : (1 : ℕ) ≠ 0)).2
    constructor <;> norm_num
  norm_num [h]

-- Exact original precision-grid consumer; raw operand construction remains outside this bill.
example (n d : ℕ) (hn : 0 < n) :
    (binomialRawFractionGrid (12*d^2) (n^2) (pow_pos hn 2)).1 =
      binomialScalarPrecisionGrid ((n : ℚ)/(d : ℚ)) := binomial_raw_precision_grid n d hn

#eval let g := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitGcd (48 : ℕ).bits (18 : ℕ).bits
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue g.bits,g.divisions,g.gates)
#eval Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReduceFraction 48 18
#eval binomialRawFractionGrid 48 18 (by decide)
#eval let g := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitGcd (89 : ℕ).bits (55 : ℕ).bits
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue g.bits,g.divisions,g.gates)

end Tests.MultivarNormGcd

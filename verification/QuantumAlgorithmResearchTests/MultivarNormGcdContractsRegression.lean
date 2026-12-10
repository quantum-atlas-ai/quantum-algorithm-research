import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialReduction
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Gcd
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Reduction
/-! Independent whole gcd/reduction contracts retain all width and positivity premises. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormGcdContracts
open QuantumAlgorithmResearch.MultivarNorm

def ExpectedG105 : Prop := ∀ xs ys : List Bool,
  let w := max xs.length ys.length
  let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitGcd xs ys
  Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.bits = Nat.gcd (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs) (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys) ∧
  r.bits.length ≤ w ∧ r.divisions ≤ 2*w ∧ r.gates ≤ w*(44*w^2+2*w)

example : ExpectedG105 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_gcd

def ExpectedG106 : Prop := ∀ a d : ℕ, 0 < d →
  let w := max a.size d.size
  let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReduceFraction a d
  r.1 = (a/Nat.gcd a d,d/Nat.gcd a d) ∧
  Nat.Coprime r.1.1 r.1.2 ∧ 0 < r.1.2 ∧ r.1.1 ≤ a ∧ r.1.2 ≤ d ∧
  r.2 ≤ w*(44*w^2+2*w)+44*w^2

example : ExpectedG106 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduce_fraction

-- This consumer includes actual normalization work, not merely the old canonical-input grid bill.
example (a d : ℕ) (hd : 0 < d) :
    let w := max a.size d.size
    let r := binomialRawFractionGrid a d hd
    r.1 = ⌈(a : ℚ)/(d : ℚ)⌉₊+1 ∧ 0 < r.1 ∧
    r.2 ≤ w*(44*w^2+2*w)+66*w^2+12*w+5 :=
  binomial_raw_fraction_grid a d hd

#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_take_exact
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_gcd
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduce_fraction
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduced_rat
#print axioms binomial_raw_fraction_grid
#print axioms binomial_raw_precision_grid

end Tests.MultivarNormGcdContracts

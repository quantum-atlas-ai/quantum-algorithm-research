import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialErasure
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Erased
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormErasureContracts
open QuantumAlgorithmResearch.MultivarNorm

-- Independent complete expectations: invalid widths, zero divisors and arbitrary fuel remain included.
def ExpectedG120 : Prop :=
  (∀ (k : ℕ) (xs ys : List Bool) (c : Bool),
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.add k xs ys c = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAdd k xs ys c).1 ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.compare k xs ys c = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitCompare k xs ys c).1 ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.subtract k xs ys c = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitSubtract k xs ys c).1) ∧
  (∀ xs ys : List Bool, Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul xs ys = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul xs ys).1 ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.divmod xs ys =
      ((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod xs ys).quotient,(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod xs ys).remainder)) ∧
  (∀ (w k : ℕ) (xs ys : List Bool),
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.gcdRun w k xs ys = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialGcdRun w k xs ys).bits) ∧
  (∀ (ns : List Bool) (k : ℕ) (a p : List Bool),
    BinomialErased.rootRun ns k a p = (binomialRegisterRun ns k a p).1.1)

example : ExpectedG120 :=
  ⟨fun k xs ys c => ⟨BinomialErased.add_eq k xs ys c,BinomialErased.compare_eq k xs ys c,
    BinomialErased.subtract_eq k xs ys c⟩,
    fun xs ys => ⟨BinomialErased.mul_eq xs ys,BinomialErased.divmod_eq xs ys⟩,
    BinomialErased.gcdRun_eq,BinomialErased.rootRun_eq⟩

def ExpectedG121 : Prop := ∀ (d z : ℚ × ℚ) (τ η : ℚ),
  BinomialErased.target d z τ η = (binomialTargetPacketArithmetic d z τ η).1.1

example : ExpectedG121 := BinomialErased.target_eq

#print axioms BinomialErased.rootRun_eq
#print axioms BinomialErased.gcdRun_eq
#print axioms BinomialErased.reduce_eq
#print axioms BinomialErased.reduced_eq
#print axioms BinomialErased.target_eq
#print axioms binomial_erased_target_resources

end Tests.MultivarNormErasureContracts

import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialStructuralConsumers
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Erased
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormStructuralContracts
open QuantumAlgorithmResearch.MultivarNorm

-- Independent expectations keep arbitrary list/fuel behavior, not just canonical examples.
def ExpectedG122 : Prop :=
  (∀ (k : ℕ) (xs ys : List Bool) (c : Bool),
    (BinomialStructural.add k xs ys c).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.add k xs ys c ∧
    (BinomialStructural.compare k xs ys c).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.compare k xs ys c ∧
    (BinomialStructural.subtract k xs ys c).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.subtract k xs ys c) ∧
  (∀ xs ys : List Bool,
    (BinomialStructural.mul xs ys).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul xs ys ∧
    (BinomialStructural.divmod xs ys).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.divmod xs ys) ∧
  (∀ (w k : ℕ) (xs ys : List Bool),
    (BinomialStructural.gcdRun w k xs ys).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.gcdRun w k xs ys) ∧
  (∀ (ns : List Bool) (k : ℕ) (a p : List Bool),
    (BinomialStructural.rootRun ns k a p).value = BinomialErased.rootRun ns k a p)

example : ExpectedG122 :=
  ⟨fun k xs ys c => ⟨BinomialStructural.add_value k xs ys c,
    BinomialStructural.compare_value k xs ys c,BinomialStructural.subtract_value k xs ys c⟩,
    fun xs ys => ⟨BinomialStructural.mul_value xs ys,BinomialStructural.divmod_value xs ys⟩,
    BinomialStructural.gcdRun_value,BinomialStructural.rootRun_value⟩

def ExpectedG123 : Prop :=
  (∀ (w : ℕ) (xs ys : List Bool), xs.length ≤ w → ys.length ≤ w →
    (BinomialStructural.gcd xs ys).cells ≤ (BinomialStructural.gcd xs ys).work ∧
    (BinomialStructural.gcd xs ys).work ≤ 1000000*(w+1)^4) ∧
  (∀ ns : List Bool,
    (BinomialStructural.rootBits ns).cells ≤ (BinomialStructural.rootBits ns).work ∧
    (BinomialStructural.rootBits ns).work ≤ 1000000*(ns.length+1)^4)

example : ExpectedG123 := ⟨BinomialStructural.gcd_bound,BinomialStructural.rootBits_bound⟩

#print axioms BinomialStructural.gcdRun_value
#print axioms BinomialStructural.rootRun_value
#print axioms BinomialStructural.divmod_bound
#print axioms BinomialStructural.gcd_bound
#print axioms BinomialStructural.rootBits_bound
#print axioms BinomialStructural.gcd_numeric
#print axioms BinomialStructural.root_numeric

end Tests.MultivarNormStructuralContracts

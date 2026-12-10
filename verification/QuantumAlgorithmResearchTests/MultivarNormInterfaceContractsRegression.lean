import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialInterfaceGrid
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormInterfaceContracts
open QuantumAlgorithmResearch.MultivarNorm

def ExpectedG127 : Prop :=
  (∀ (s t : Bool) (xs ys : List Bool),
    let r := BinomialStructural.signedAdd s t xs ys
    r.value = BinomialErased.signedAdd s t xs ys ∧ r.cells ≤ r.work ∧
    r.work ≤ 200*(max xs.length ys.length+1)^2) ∧
  (∀ a b : ℤ,
    (BinomialStructural.intMul a b).value = BinomialErased.intMul a b ∧
    (BinomialStructural.intAdd a b).value = BinomialErased.intAdd a b ∧
    (BinomialStructural.intSub a b).value = BinomialErased.intSub a b ∧
    ∀ r ∈ [BinomialStructural.intMul a b,BinomialStructural.intAdd a b,BinomialStructural.intSub a b],
      r.cells ≤ r.work ∧ r.work ≤ 10000*(max a.natAbs.size b.natAbs.size+1)^3)

example : ExpectedG127 := ⟨fun s t xs ys =>
  ⟨BinomialStructural.signedAdd_value s t xs ys,(BinomialStructural.signedAdd_bound s t xs ys).2⟩,
  BinomialStructural.integer_interfaces⟩

def ExpectedG128 : Prop := ∀ a b : ℚ,
  (BinomialStructural.ratMul a b).value = a*b ∧
  (BinomialStructural.ratDiv a b).value = a/b ∧
  (BinomialStructural.ratAdd a b).value = a+b ∧
  (BinomialStructural.ratSub a b).value = a-b ∧
  ∀ r ∈ [BinomialStructural.ratMul a b,BinomialStructural.ratDiv a b,
    BinomialStructural.ratAdd a b,BinomialStructural.ratSub a b],
    r.cells ≤ r.work ∧
    r.work ≤ 2000000000*(max (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a).size (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b).size+1)^4

example : ExpectedG128 := BinomialStructural.rational_interfaces

def ExpectedG129 : Prop := ∀ q : ℚ,
  (BinomialStructural.floor q).value = BinomialErased.floor q ∧
  (BinomialStructural.ceil q).value = BinomialErased.ceil q ∧
  (BinomialStructural.grid q).value = BinomialErased.grid q ∧
  ∀ c ∈ [((BinomialStructural.floor q).cells,(BinomialStructural.floor q).work),
    ((BinomialStructural.ceil q).cells,(BinomialStructural.ceil q).work),
    ((BinomialStructural.grid q).cells,(BinomialStructural.grid q).work)],
    c.1 ≤ c.2 ∧ c.2 ≤ 10000*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+1)^3

example : ExpectedG129 := BinomialStructural.grid_interfaces

#print axioms BinomialStructural.integer_interfaces
#print axioms BinomialStructural.rational_interfaces
#print axioms BinomialStructural.grid_interfaces

end Tests.MultivarNormInterfaceContracts

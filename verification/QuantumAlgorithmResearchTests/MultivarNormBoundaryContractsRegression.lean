import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialBoundaryNormalization
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Erased
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormBoundaryContracts
open QuantumAlgorithmResearch.MultivarNorm

-- Independent complete expectations retain conversion costs and raw input widths.
def ExpectedG124 : Prop :=
  (∀ n : ℕ, (BinomialStructural.encode n).value = n.bits ∧
    (BinomialStructural.encode n).cells = n.size ∧
    (BinomialStructural.encode n).cells ≤ (BinomialStructural.encode n).work ∧
    (BinomialStructural.encode n).work ≤ 10*(n.size+1)^2) ∧
  (∀ xs : List Bool, (BinomialStructural.decode xs).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs ∧
    (BinomialStructural.decode xs).cells = 0 ∧
    (BinomialStructural.decode xs).work ≤ 10*(xs.length+1)^2)

example : ExpectedG124 := ⟨BinomialStructural.encode_spec,BinomialStructural.decode_spec⟩

def ExpectedG125 : Prop :=
  (∀ n : ℕ, (BinomialStructural.root n).value = BinomialErased.root n ∧
    (BinomialStructural.root n).cells ≤ (BinomialStructural.root n).work ∧
    (BinomialStructural.root n).work ≤ 2000000*(n.size+1)^4) ∧
  (∀ a d : ℕ, (BinomialStructural.reduce a d).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.reduce a d ∧
    (BinomialStructural.reduce a d).cells ≤ (BinomialStructural.reduce a d).work ∧
    (BinomialStructural.reduce a d).work ≤ 2000000*(max a.size d.size+1)^4)

example : ExpectedG125 := ⟨BinomialStructural.root_spec,BinomialStructural.reduce_spec⟩

def ExpectedG126 : Prop :=
  (∀ (a d : ℕ) (hd : 0 < d),
    (BinomialStructural.reduced a d hd).value = BinomialErased.reduced a d hd ∧
    (BinomialStructural.reduced a d hd).cells ≤ (BinomialStructural.reduced a d hd).work ∧
    (BinomialStructural.reduced a d hd).work ≤ 3000000*(max a.size d.size+1)^4) ∧
  (∀ (a : ℤ) (d : ℕ),
    let w := max a.natAbs.size d.size
    let r := BinomialStructural.signed a d
    r.value = mkRat a d ∧ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight r.value).size ≤ max 1 w ∧
    r.cells ≤ r.work ∧ r.work ≤ 4000000*(w+1)^4)

example : ExpectedG126 := ⟨BinomialStructural.reduced_spec,BinomialStructural.signed_spec⟩

#print axioms BinomialStructural.encode_spec
#print axioms BinomialStructural.decode_spec
#print axioms BinomialStructural.root_spec
#print axioms BinomialStructural.reduce_spec
#print axioms BinomialStructural.reduced_spec
#print axioms BinomialStructural.signed_spec
#print axioms BinomialStructural.root_complete
#print axioms BinomialStructural.reduce_complete

end Tests.MultivarNormBoundaryContracts

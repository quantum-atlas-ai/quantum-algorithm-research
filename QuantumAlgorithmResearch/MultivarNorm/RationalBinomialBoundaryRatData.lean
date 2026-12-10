module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialBoundaryCalls
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Reduction
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
/-! # Canonical rational boundary construction in the source-cost model

The computed reduction supplies the fields. Source-width tariffs include field
assembly and sign inspection; cells retain their Bool-list-only meaning.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

/-- Build the canonical Rat without a second runtime normalization. -/
def reduced (a d : ℕ) (hd : 0 < d) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℚ :=
  let r := reduce a d
  let q : ℚ := ⟨(r.value.1 : ℤ),r.value.2,
    by change (reduce a d).value.2 ≠ 0
       rw [reduce_value,BinomialErased.reduce_eq]
       exact (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduce_fraction a d hd).2.2.1.ne',
    by change ((reduce a d).value.1 : ℤ).natAbs.Coprime (reduce a d).value.2
       rw [reduce_value,BinomialErased.reduce_eq]
       simpa only [Int.natAbs_natCast] using (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduce_fraction a d hd).2.1⟩
  ⟨q,r.work+3+r.value.1.size+r.value.2.size,r.cells⟩

/-- Sign extraction, denominator test and field attachment have explicit source tariffs. -/
def signed (a : ℤ) (d : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℚ :=
  if hd : d = 0 then ⟨0,5+d.size,0⟩ else
    let r := reduced a.natAbs d (Nat.pos_of_ne_zero hd)
    ⟨if a < 0 then -r.value else r.value,r.work+8+2*a.natAbs.size+2*d.size,r.cells⟩

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

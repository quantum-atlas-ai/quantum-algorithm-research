module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Gcd
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Division
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Reduction
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialCeil
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGcdData
/-! # Actual gcd reduction of a raw nonnegative rational input

The positive denominator is explicit. Canonical Rat records are constructed from
proved coprime outputs, not by secretly calling a second normalization algorithm.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem quotient_cost (xs ys : List Bool) (w : ℕ)
    (hx : xs.length ≤ w) (hy : ys.length ≤ w) (hp : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod ys xs).gates ≤ 22*w^2 := by
  have hg := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_divmod ys xs hp).2.2.2.2.2
  have hm := Nat.mul_le_mul hx (Nat.add_le_add hx hy)
  nlinarith


end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm



private theorem reduced_height (a d : ℕ) (hd : 0 < d) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReducedRat a d hd).1).size ≤ max a.size d.size := by
  have hr := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduce_fraction a d hd
  have hn := (Nat.size_le_size hr.2.2.2.1).trans (le_max_left a.size d.size)
  have hb := (Nat.size_le_size hr.2.2.2.2.1).trans (le_max_right a.size d.size)
  simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReducedRat,Int.natAbs_natCast]
  rcases le_total (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReduceFraction a d).1.1 (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReduceFraction a d).1.2 with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact hn

/-- A raw fraction supplies the grid through this computed gcd and these computed quotients. -/
def binomialRawFractionGrid (a d : ℕ) (hd : 0 < d) : ℕ × ℕ :=
  let q := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReducedRat a d hd
  let g := binomialRatGridCeil q.1
  (g.1,q.2+g.2)

/-- Raw normalization and ceiling costs are both retained; no full source-program claim. -/
theorem binomial_raw_fraction_grid (a d : ℕ) (hd : 0 < d) :
    let w := max a.size d.size
    let r := binomialRawFractionGrid a d hd
    r.1 = ⌈(a : ℚ)/(d : ℚ)⌉₊+1 ∧ 0 < r.1 ∧
    r.2 ≤ w*(44*w^2+2*w)+66*w^2+12*w+5 := by
  let w := max a.size d.size
  let q := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialReducedRat a d hd
  have hq : q.1 = (a : ℚ)/(d : ℚ) := by
    rw [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduced_rat]
    rw [← Rat.divInt_ofNat,Rat.divInt_eq_div]
    rfl
  obtain ⟨hv,hp,hg⟩ := binomial_rat_grid_ceil q.1
  have hh := reduced_height a d hd
  have hm := Nat.mul_self_le_mul_self hh
  have hr := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduce_fraction a d hd).2.2.2.2.2
  refine ⟨hv.trans (congrArg (fun v : ℚ => ⌈v⌉₊+1) hq),hp,?_⟩
  change q.2+(binomialRatGridCeil q.1).2 ≤ w*(44*w^2+2*w)+66*w^2+12*w+5
  change q.2 ≤ w*(44*w^2+2*w)+44*w^2 at hr
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q.1).size ≤ w at hh
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q.1).size*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q.1).size ≤ w*w at hm
  nlinarith

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- The raw fraction entry supplies the original precision grid; constructing 12*d^2/n^2 is separate. -/
theorem binomial_raw_precision_grid (n d : ℕ) (hn : 0 < n) :
    (binomialRawFractionGrid (12*d^2) (n^2) (pow_pos hn 2)).1 =
      binomialScalarPrecisionGrid ((n : ℚ)/(d : ℚ)) := by
  rw [(binomial_raw_fraction_grid _ _ (pow_pos hn 2)).1]
  simp only [binomialScalarPrecisionGrid,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,div_pow,div_div_eq_mul_div]

end QuantumAlgorithmResearch.MultivarNorm

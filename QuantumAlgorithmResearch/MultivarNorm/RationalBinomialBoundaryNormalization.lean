module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialBoundaryRatData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Product
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Reduction
/-! # Canonical rational and numeric consumers with complete boundary tariffs

Shared encodings are an explicit evaluation schedule, not an assumption that a
compiler removes duplicate conversions in an older source expression.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

@[simp] theorem reduced_value (a d : ℕ) (hd : 0 < d) :
    (reduced a d hd).value = BinomialErased.reduced a d hd := by
  simp only [reduced,BinomialErased.reduced,reduce_value]

/-- Construction uses the actual two normalized fields, not a second normalization. -/
theorem reduced_spec (a d : ℕ) (hd : 0 < d) :
    (reduced a d hd).value = BinomialErased.reduced a d hd ∧
    (reduced a d hd).cells ≤ (reduced a d hd).work ∧
    (reduced a d hd).work ≤ 3000000*(max a.size d.size+1)^4 := by
  refine ⟨reduced_value a d hd,?_⟩
  dsimp only [reduced]
  generalize hr : reduce a d = r
  have rc := reduce_spec a d; rw [hr] at rc
  have old := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduce_fraction a d hd
  have rl : r.value.1 ≤ a ∧ r.value.2 ≤ d := by
    rw [rc.1,BinomialErased.reduce_eq]
    exact ⟨old.2.2.2.1,old.2.2.2.2.1⟩
  have hn := Nat.size_le_size rl.1
  have hdw := Nat.size_le_size rl.2
  let B := max a.size d.size+1
  have hp : 1 ≤ B := by dsimp [B]; omega
  have h14 : B ≤ B^4 := by simpa only [pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 4)
  have hg : r.work ≤ 2000000*B^4 := rc.2.2
  constructor
  · omega
  · change r.work+3+r.value.1.size+r.value.2.size ≤ 3000000*B^4
    dsimp [B] at h14 hp ⊢; omega

@[simp] theorem signed_value (a : ℤ) (d : ℕ) : (signed a d).value = BinomialErased.signed a d := by
  simp only [signed,BinomialErased.signed,reduced_value]
  split <;> rfl

/-- Zero denominator and negative numerator use the same canonical values and width accounting. -/
theorem signed_spec (a : ℤ) (d : ℕ) :
    let w := max a.natAbs.size d.size
    let r := signed a d
    r.value = mkRat a d ∧ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight r.value).size ≤ max 1 w ∧
    r.cells ≤ r.work ∧ r.work ≤ 4000000*(w+1)^4 := by
  have he : (signed a d).value = (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedRat a d).1 := by rw [signed_value,BinomialErased.signed_eq]
  have ho := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_signed_rat a d
  refine ⟨he.trans ho.1,?_,?_⟩
  · rw [he]; exact ho.2.1
  by_cases hd : d = 0
  · simp only [signed,dif_pos hd]
    subst d
    simp only [Nat.size_zero,max_zero]
    constructor
    · omega
    · have hp : 0 < (a.natAbs.size+1)^4 := by positivity
      omega
  · have hr := reduced_spec a.natAbs d (Nat.pos_of_ne_zero hd)
    simp only [signed,dif_neg hd]
    let B := max a.natAbs.size d.size+1
    have hp : 1 ≤ B := by dsimp [B]; omega
    have h14 : B ≤ B^4 := by simpa only [pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 4)
    have hg : (reduced a.natAbs d (Nat.pos_of_ne_zero hd)).work ≤ 3000000*B^4 := hr.2.2
    constructor
    · omega
    · change (reduced a.natAbs d (Nat.pos_of_ne_zero hd)).work+8+2*a.natAbs.size+2*d.size ≤ 4000000*B^4
      dsimp [B] at h14 hp ⊢; omega

/-- Correct root and the full numeric-boundary budget belong to one interpreted result. -/
theorem root_complete (n : ℕ) :
    (root n).value = Nat.sqrt n ∧ (root n).cells ≤ (root n).work ∧
    (root n).work ≤ 2000000*(n.size+1)^4 := by
  refine ⟨?_,(root_spec n).2⟩
  rw [root_value,← rootBits_decode]
  exact (root_numeric n).1

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

/-- The same fully converted result supplies the canonical integers and its source budget. -/
theorem reduce_complete (a d : ℕ) (hd : 0 < d) :
    let r := reduce a d
    r.value = (a/Nat.gcd a d,d/Nat.gcd a d) ∧
    Nat.Coprime r.value.1 r.value.2 ∧ 0 < r.value.2 ∧
    r.cells ≤ r.work ∧ r.work ≤ 2000000*(max a.size d.size+1)^4 := by
  have h := reduce_spec a d
  have old := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_reduce_fraction a d hd
  refine ⟨?_,?_,?_,h.2⟩
  · rw [h.1,BinomialErased.reduce_eq]; exact old.1
  · rw [h.1,BinomialErased.reduce_eq]; exact old.2.1
  · rw [h.1,BinomialErased.reduce_eq]; exact old.2.2.1

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

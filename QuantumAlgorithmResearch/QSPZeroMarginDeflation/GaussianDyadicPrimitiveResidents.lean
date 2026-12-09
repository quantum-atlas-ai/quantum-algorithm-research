module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPrimitiveLifetimeModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Unconditional numerical-word coverage, independent of correctness/budget assumptions. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G344: both natural inputs and the entire numerical result are resident. -/
theorem gaussian_natural_mul_live_resident (x y : ℕ) :
    let r := gaussianNaturalMulLive x y
    x.size + y.size + 2 ≤ r.peak ∧ r.previous.value.size + r.previous.rounds.size + 2 ≤ r.peak := by
  induction x using Nat.binaryRec' with
  | zero => simp [gaussianNaturalMulLive]
  | bit bit x hb _ih =>
    have hn := Nat.size_bit (Nat.bit_ne_zero_iff.mpr hb)
    dsimp only
    unfold gaussianNaturalMulLive
    rw [Nat.binaryRec_eq bit x (.inr hb)]
    dsimp only [gaussianMulLiveStep]
    constructor <;> omega

/-- G345: division coverage holds even for D=0; no quotient correctness is used. -/
theorem gaussian_natural_division_live_resident (D n : ℕ) :
    let r := gaussianNaturalDivisionLive D n
    D.size + n.size + 2 ≤ r.peak ∧
    r.previous.value.quotient.size + r.previous.value.remainder.size + r.previous.value.rounds.size + 3 ≤ r.peak := by
  induction n using Nat.binaryRec' with
  | zero => simp [gaussianNaturalDivisionLive]
  | bit bit n hb _ih =>
    have hn := Nat.size_bit (Nat.bit_ne_zero_iff.mpr hb)
    dsimp only
    unfold gaussianNaturalDivisionLive
    rw [Nat.binaryRec_eq bit n (.inr hb)]
    dsimp only [gaussianDivisionLiveStep]
    constructor <;> omega

/-- G346: signed inputs, product and radix counter occur in this very run. -/
theorem gaussian_signed_mul_live_resident (x y : ℤ) :
    let r := gaussianSignedMulLive x y
    x.natAbs.size + y.natAbs.size + 2 ≤ r.peak ∧
    r.previous.value.natAbs.size + r.previous.rounds.size + 2 ≤ r.peak := by
  dsimp only [gaussianSignedMulLive]
  constructor <;> omega

/-- G347: both signed quotient and remainder, including the zero divisor branch. -/
theorem gaussian_signed_division_live_resident (n : ℤ) (D : ℕ) :
    let r := gaussianSignedDivisionLive n D
    n.natAbs.size + D.size + 2 ≤ r.peak ∧
    r.previous.value.quotient.natAbs.size + r.previous.value.remainder.natAbs.size + r.previous.value.rounds.size + 3 ≤ r.peak := by
  by_cases hD : D = 0
  · subst D
    simp only [gaussianSignedDivisionLive, if_true, Int.natAbs_zero, Nat.size_zero, Nat.add_zero, Nat.zero_add]
    omega
  · dsimp only [gaussianSignedDivisionLive]
    rw [if_neg hD]
    split_ifs <;> dsimp only <;> constructor <;> omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

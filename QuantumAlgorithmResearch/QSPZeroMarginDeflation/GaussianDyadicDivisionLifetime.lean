module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPrimitiveLifetimeModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmetic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Same quotient/remainder recursion, now retaining suspended numerical frames. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem div_live_bit (D n : ℕ) (bit : Bool) (hb : n = 0 → bit = true) :
    gaussianNaturalDivisionLive D (Nat.bit bit n) =
      gaussianDivisionLiveStep D n bit (gaussianNaturalDivisionLive D n) := by
  unfold gaussianNaturalDivisionLive
  rw [Nat.binaryRec_eq bit n (.inr hb)]

theorem gaussian_natural_division_live_previous (D n : ℕ) :
    (gaussianNaturalDivisionLive D n).previous = gaussianChargedNaturalDivision D n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit bit n hb ih =>
    rw [div_live_bit D n bit hb]
    dsimp only [gaussianDivisionLiveStep]
    rw [ih]
    unfold gaussianChargedNaturalDivision
    rw [Nat.binaryRec_eq bit n (.inr hb)]

theorem gaussian_signed_division_live_previous (n : ℤ) (D : ℕ) :
    (gaussianSignedDivisionLive n D).previous = gaussianChargedSignedDivision n D := by
  by_cases hD : D = 0
  · simp [gaussianSignedDivisionLive, gaussianChargedSignedDivision, hD]
  · simp only [gaussianSignedDivisionLive, gaussianChargedSignedDivision, if_neg hD]
    rw [gaussian_natural_division_live_previous]

private theorem div_live_state (D n : ℕ) (hD : 0 < D) :
    (gaussianNaturalDivision D n).quotient.size ≤ n.size ∧
    (gaussianNaturalDivision D n).remainder.size ≤ n.size ∧
    (gaussianNaturalDivision D n).rounds = n.size := by
  have h := gaussian_natural_division_correct D n hD
  have hm : (gaussianNaturalDivision D n).quotient ≤ D * (gaussianNaturalDivision D n).quotient :=
    Nat.le_mul_of_pos_left _ hD
  exact ⟨Nat.size_le_size (by nlinarith only [h.1, hm]),
    Nat.size_le_size (by nlinarith only [h.1]), h.2.2⟩

private theorem div_live_step_bound (D n : ℕ) (bit : Bool) (hD : 0 < D)
    (hb : n = 0 → bit = true) :
    (gaussianDivisionLiveStep D n bit (gaussianNaturalDivisionLive D n)).peak ≤
      max (n.size + D.size + 4 + (gaussianNaturalDivisionLive D n).peak)
        (32 * ((Nat.bit bit n).size + D.size + 4)) := by
  have pre := div_live_state D n hD
  have post := div_live_state D (Nat.bit bit n) hD
  have eqstep : gaussianNaturalDivision D (Nat.bit bit n) = gaussianDivisionStep D bit (gaussianNaturalDivision D n) := by
    unfold gaussianNaturalDivision
    rw [Nat.binaryRec_eq bit n (.inr hb)]
  rw [eqstep] at post
  have hr : (gaussianNaturalDivision D n).rounds.size ≤ n.size := by
    rw [pre.2.2]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hr' : (gaussianDivisionStep D bit (gaussianNaturalDivision D n)).rounds.size ≤ (Nat.bit bit n).size := by
    rw [post.2.2]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have ht : (Nat.bit bit (gaussianNaturalDivision D n).remainder).size ≤ n.size + 1 := by
    apply Nat.size_le.mpr
    have hh := Nat.size_le.mp pre.2.1
    cases bit <;> simp [Nat.bit, pow_succ] <;> omega
  have hn := Nat.size_bit (Nat.bit_ne_zero_iff.mpr hb)
  dsimp only [gaussianDivisionLiveStep]
  rw [gaussian_natural_division_live_previous, gaussian_charged_natural_value]
  apply max_le_max (le_refl _)
  omega

theorem gaussian_natural_division_live_peak (D n : ℕ) (hD : 0 < D) :
    (gaussianNaturalDivisionLive D n).peak ≤ 32 * (n.size + 1) * (n.size + D.size + 4) := by
  induction n using Nat.binaryRec' with
  | zero => simp [gaussianNaturalDivisionLive]
  | bit bit n hb ih =>
    rw [div_live_bit D n bit hb]
    apply (div_live_step_bound D n bit hD hb).trans
    rw [Nat.size_bit (Nat.bit_ne_zero_iff.mpr hb)]
    apply max_le <;> nlinarith only [ih, Nat.zero_le n.size, Nat.zero_le D.size]

/-- G331: all divisors preserve the record; positivity supplies the bound. -/
theorem gaussian_natural_division_live_certificate (D n : ℕ) :
    (gaussianNaturalDivisionLive D n).previous = gaussianChargedNaturalDivision D n ∧
    (0 < D → (gaussianNaturalDivisionLive D n).peak ≤ 32 * (n.size + 1) * (n.size + D.size + 4)) :=
  ⟨gaussian_natural_division_live_previous D n, gaussian_natural_division_live_peak D n⟩


/-- G332: negative corrections and the immediate zero-divisor return are included. -/
theorem gaussian_signed_division_live_certificate (n : ℤ) (D : ℕ) :
    (gaussianSignedDivisionLive n D).previous = gaussianChargedSignedDivision n D ∧
    (gaussianSignedDivisionLive n D).peak ≤ 128 * (n.natAbs.size + D.size + 4) ^ 2 := by
  refine ⟨gaussian_signed_division_live_previous n D, ?_⟩
  by_cases hD : D = 0
  · subst D
    simp only [gaussianSignedDivisionLive, if_true, Nat.size_zero, Nat.add_zero]
    nlinarith only [Nat.zero_le n.natAbs.size]
  have hd := Nat.pos_of_ne_zero hD
  let W := n.natAbs.size + D.size + 4
  let r := gaussianNaturalDivision D n.natAbs
  let value : GaussianSignedDivisionRun :=
    if 0 ≤ n then ⟨r.quotient, r.remainder, r.rounds⟩ else
    if r.remainder = 0 then ⟨-(r.quotient : ℤ), 0, r.rounds⟩ else
      ⟨-(r.quotient : ℤ) - 1, (D : ℤ) - r.remainder, r.rounds⟩
  have he : value = gaussianSignedDivision n D := by
    simp only [value, gaussianSignedDivision, if_neg hD, r]
  have pre := div_live_state D n.natAbs hd
  have hr : r.rounds.size ≤ n.natAbs.size := by
    change (gaussianNaturalDivision D n.natAbs).rounds.size ≤ _
    rw [pre.2.2]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have work := gaussian_signed_division_work_bits n D hd
  have hq : value.quotient.natAbs.size ≤ max n.natAbs.size D.size + 2 := by
    rw [he]; apply work; simp [gaussianSignedDivisionWork, hD]
  have hm : value.remainder.natAbs.size ≤ max n.natAbs.size D.size + 2 := by
    rw [he]; apply work; simp [gaussianSignedDivisionWork, hD]
  have hpreq : r.quotient.size ≤ n.natAbs.size := pre.1
  have hprer : r.remainder.size ≤ n.natAbs.size := pre.2.1
  have correction : r.quotient.size + r.remainder.size + value.quotient.natAbs.size +
      value.remainder.natAbs.size + r.rounds.size + 12 ≤ 8 * W := by
    dsimp only [W]; omega
  have hp := gaussian_natural_division_live_peak D n.natAbs hd
  change (gaussianNaturalDivisionLive D n.natAbs).peak ≤ 32 * (n.natAbs.size + 1) * W at hp
  have hW : 1 ≤ W := by dsimp only [W]; omega
  have hs : W ≤ W ^ 2 := by nlinarith only [hW]
  have hmul := Nat.mul_le_mul_right W (show n.natAbs.size + 1 ≤ W by dsimp only [W]; omega)
  have hpeak : (gaussianNaturalDivisionLive D n.natAbs).peak ≤ 32 * W ^ 2 := by
    nlinarith only [hp, hmul]
  dsimp only [gaussianSignedDivisionLive]
  rw [if_neg hD, gaussian_natural_division_live_previous, gaussian_charged_natural_value]
  change W + max (gaussianNaturalDivisionLive D n.natAbs).peak
    (r.quotient.size + r.remainder.size + value.quotient.natAbs.size +
      value.remainder.natAbs.size + r.rounds.size + 12) ≤ 128 * W ^ 2
  rw [add_max]
  apply max_le <;> nlinarith only [hpeak, correction, hs]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

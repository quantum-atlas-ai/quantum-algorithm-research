module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivisionCostModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivision

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! A quadratic bound in the declared scan-charge semantics. This connects
the actual branch/state widths, rather than treating division as unit cost.
The host runtime, cost instrumentation and allocation are not certified. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem charged_natural_bit (D n : ℕ) (bit : Bool) (hb : n = 0 → bit = true) :
    gaussianChargedNaturalDivision D (Nat.bit bit n) =
      ⟨gaussianDivisionStep D bit (gaussianChargedNaturalDivision D n).value,
        (gaussianChargedNaturalDivision D n).charge +
          gaussianDivisionStepCharge D n bit (gaussianChargedNaturalDivision D n).value⟩ := by
  unfold gaussianChargedNaturalDivision
  rw [Nat.binaryRec_eq bit n (.inr hb)]

/-- Instrumentation shares the recursion and preserves its entire state. -/
theorem gaussian_charged_natural_value (D n : ℕ) :
    (gaussianChargedNaturalDivision D n).value = gaussianNaturalDivision D n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit bit n hb ih =>
    rw [charged_natural_bit D n bit hb]
    change gaussianDivisionStep D bit (gaussianChargedNaturalDivision D n).value = _
    rw [ih]
    unfold gaussianNaturalDivision
    rw [Nat.binaryRec_eq bit n (.inr hb)]

private theorem division_step_charge_bound (D n : ℕ) (bit : Bool) (hD : 0 < D)
    (hb : n = 0 → bit = true) :
    gaussianDivisionStepCharge D n bit (gaussianNaturalDivision D n) ≤
      16 * ((Nat.bit bit n).size + D.size + 2) := by
  have hc := gaussian_natural_division_correct D n hD
  have hm : (gaussianNaturalDivision D n).quotient ≤ D * (gaussianNaturalDivision D n).quotient :=
    Nat.le_mul_of_pos_left _ hD
  have hq : (gaussianNaturalDivision D n).quotient ≤ n := by nlinarith only [hc.1, hm]
  have hr : (gaussianNaturalDivision D n).remainder ≤ n := by nlinarith only [hc.1]
  have hqbits := Nat.size_le_size hq
  have hrbits := Nat.size_le_size hr
  have ht : Nat.bit bit (gaussianNaturalDivision D n).remainder ≤ Nat.bit bit n := by
    cases bit <;> simp [Nat.bit] <;> omega
  have htbits := Nat.size_le_size ht
  have hcBits : (gaussianNaturalDivision D n).rounds.size ≤ n.size := by
    rw [hc.2.2]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hn : (Nat.bit bit n).size = n.size + 1 := by
    exact Nat.size_bit (Nat.bit_ne_zero_iff.mpr hb)
  dsimp only [gaussianDivisionStepCharge]
  split_ifs <;> omega

/-- The sum of actual local fees has a quadratic public envelope. -/
theorem gaussian_charged_natural_bound (D n : ℕ) (hD : 0 < D) :
    (gaussianChargedNaturalDivision D n).charge ≤
      D.size + 1 + 16 * n.size * (n.size + D.size + 2) := by
  induction n using Nat.binaryRec' with
  | zero => simp [gaussianChargedNaturalDivision]
  | bit bit n hb ih =>
    rw [charged_natural_bit D n bit hb]
    dsimp only
    rw [gaussian_charged_natural_value]
    have hstep := division_step_charge_bound D n bit hD hb
    have hn : (Nat.bit bit n).size = n.size + 1 := Nat.size_bit (Nat.bit_ne_zero_iff.mpr hb)
    rw [hn] at hstep ⊢
    nlinarith only [ih, hstep]

/-- G213: explicit scan fees and the original exact signed result. -/
theorem gaussian_charged_signed_certificate (n : ℤ) (D : ℕ) :
    let r := gaussianChargedSignedDivision n D
    r.value = gaussianSignedDivision n D ∧
    r.charge ≤ 64 * (n.natAbs.size + D.size + 2) ^ 2 := by
  by_cases hD : D = 0
  · subst D
    refine ⟨rfl, ?_⟩
    change n.natAbs.size + 1 ≤ 64 * (n.natAbs.size + 2) ^ 2
    nlinarith
  have hvalue : (gaussianChargedSignedDivision n D).value = gaussianSignedDivision n D := by
    dsimp only [gaussianChargedSignedDivision, gaussianSignedDivision]
    simp only [if_neg hD, gaussian_charged_natural_value]
  refine ⟨hvalue, ?_⟩
  let W := n.natAbs.size + D.size + 2
  have hW : 1 ≤ W := by dsimp only [W]; omega
  have hsq : W ≤ W ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hW (show (1 : ℕ) ≤ 2 by decide)
  have hm := Nat.mul_le_mul_right W (show n.natAbs.size ≤ W by dsimp only [W]; omega)
  have hcost := gaussian_charged_natural_bound D n.natAbs (Nat.pos_of_ne_zero hD)
  change (gaussianChargedSignedDivision n D).charge ≤ 64 * W ^ 2
  dsimp only [gaussianChargedSignedDivision]
  rw [if_neg hD]
  change (gaussianChargedNaturalDivision D n.natAbs).charge + 6 * W ≤ _
  have hDsmall : D.size + 1 ≤ W := by dsimp only [W]; omega
  change (gaussianChargedNaturalDivision D n.natAbs).charge ≤ D.size + 1 + 16 * n.natAbs.size * W at hcost
  nlinarith only [hcost, hm, hsq, hDsmall]

/-- G214: charging the concrete rounding quotient has the stated input budget. -/
theorem gaussian_charged_round_certificate (b : ℕ) (n : ℤ) (D : ℕ) :
    let r := gaussianChargedSignedDivision ((2 : ℤ) ^ b * n) D
    r.value.quotient = gaussianBinaryRound b n D ∧
    r.charge ≤ 64 * (b + n.natAbs.size + D.size + 3) ^ 2 := by
  have h := gaussian_charged_signed_certificate ((2 : ℤ) ^ b * n) D
  refine ⟨congrArg GaussianSignedDivisionRun.quotient h.1, ?_⟩
  have hp : ((2 : ℤ) ^ b).natAbs.size ≤ b + 1 := by norm_num [Int.natAbs_pow, Nat.size_pow]
  have hm := gaussian_integer_mul_bits ((2 : ℤ) ^ b) n (b + 1) n.natAbs.size hp (le_refl _)
  exact h.2.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 2))

/-- G215: actual final exp division data discharge the scan-model operand bounds. -/
theorem gaussian_charged_binary_exp_certificate (a B b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianChargedBinaryExp a x B b
    let W := gaussianIntegerExpBits a x B b
    r.value = gaussianIntegerDyadicExp a x B b ∧
    r.divisionCharge ≤ 512 * (W + 1) ^ 2 ∧ r.radixRounds ≤ 2 * W := by
  let f := gaussianIntegerExpFraction a x B (b + 2)
  let W := gaussianIntegerExpBits a x B b
  let u : ℤ := (2 : ℤ) ^ b * f.numerator.1
  let v : ℤ := (2 : ℤ) ^ b * f.numerator.2
  have hwork := (gaussian_integer_exp_work_bits a x B b).2.2
  have hu : u.natAbs.size ≤ W := hwork u (by simp [gaussianIntegerExpWork, u, f])
  have hv : v.natAbs.size ≤ W := hwork v (by simp [gaussianIntegerExpWork, v, f])
  have hd : f.denominator.size ≤ W := by
    have h := hwork (f.denominator : ℤ) (by simp [gaussianIntegerExpWork, f])
    simpa only [Int.natAbs_natCast] using h
  have hr := gaussian_charged_signed_certificate u f.denominator
  have hi := gaussian_charged_signed_certificate v f.denominator
  have hrc : (gaussianChargedSignedDivision u f.denominator).charge ≤ 256 * (W + 1) ^ 2 := by
    apply hr.2.trans
    have hm := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega : u.natAbs.size + f.denominator.size + 2 ≤ 2 * (W + 1)) 2)
    nlinarith only [hm]
  have hic : (gaussianChargedSignedDivision v f.denominator).charge ≤ 256 * (W + 1) ^ 2 := by
    apply hi.2.trans
    have hm := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega : v.natAbs.size + f.denominator.size + 2 ≤ 2 * (W + 1)) 2)
    nlinarith only [hm]
  have rounds (n : ℤ) (hn : n.natAbs.size ≤ W) :
      (gaussianChargedSignedDivision n f.denominator).value.rounds ≤ W := by
    rw [(gaussian_charged_signed_certificate n f.denominator).1,
      (gaussian_signed_division_correct n f.denominator).2.2]
    split_ifs <;> omega
  dsimp only [gaussianChargedBinaryExp]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [gaussianIntegerDyadicExp]
    rw [hr.1, hi.1, (gaussian_signed_division_correct u f.denominator).1,
      (gaussian_signed_division_correct v f.denominator).1]
  · change (gaussianChargedSignedDivision u f.denominator).charge +
      (gaussianChargedSignedDivision v f.denominator).charge ≤ 512 * (W + 1) ^ 2
    omega
  · exact (Nat.add_le_add (rounds u hu) (rounds v hv)).trans (by omega)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDivisionMemoryModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivisionCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! The allocation-to-fee bridge for the actual binary recursion. The arena
retains every saved prefix; the public bound is intentionally quadratic. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

theorem gaussian_division_allocated_append (xs ys : List GaussianDivisionCell) :
    gaussianDivisionAllocated (xs ++ ys) =
      gaussianDivisionAllocated xs + gaussianDivisionAllocated ys := by
  induction xs with
  | nil => simp [gaussianDivisionAllocated]
  | cons c cs ih => simp [gaussianDivisionAllocated, ih, Nat.add_assoc]

/-- Derived from the transition rule, with no assumed peak budget. -/
theorem gaussian_division_arena_peak (initial : ℕ) (cs : List GaussianDivisionCell) :
    gaussianDivisionArenaPeak initial cs = initial + gaussianDivisionAllocated cs := by
  induction cs generalizing initial with
  | nil => rfl
  | cons c cs ih =>
    simp only [gaussianDivisionArenaPeak, ih, gaussianDivisionAllocated]
    omega

private theorem memory_bit_size (b : Bool) (n : ℕ) :
    (n + n + b.toNat).size ≤ n.size + 1 := by
  have he : n + n + b.toNat = Nat.bit b n := by cases b <;> simp [Nat.bit] <;> omega
  rw [he]
  by_cases hz : Nat.bit b n = 0
  · simp [hz]
  · rw [Nat.size_bit hz]

private theorem memory_double_size (n : ℕ) : (n + n).size ≤ n.size + 1 := by
  simpa using memory_bit_size false n

private theorem memory_succ_size (n : ℕ) : (n + 1).size ≤ n.size + 1 :=
  (Nat.size_le_size (by omega : n + 1 ≤ n + n + 1)).trans (memory_bit_size true n)

theorem gaussian_memory_division_step_value (D : ℕ) (bit : Bool) (r : GaussianNaturalDivisionRun) :
    (gaussianMemoryDivisionStep D bit r).erasure = gaussianDivisionStep D bit r := by
  have hb (n : ℕ) : n + n + bit.toNat = Nat.bit bit n := by
    cases bit <;> simp [Nat.bit] <;> omega
  simp only [gaussianMemoryDivisionStep, gaussianScanNatAdd, gaussianScanNatSub]
  simp only [hb]
  by_cases h : D ≤ Nat.bit bit r.remainder
  · simp [gaussianDivisionStep, h]
    simp [two_mul]
  · simp [gaussianDivisionStep, h]
    simp [two_mul]

private theorem memory_step_allocation (D : ℕ) (bit : Bool) (r : GaussianNaturalDivisionRun) :
    gaussianDivisionAllocated (gaussianMemoryDivisionStep D bit r).allocations ≤
      32 * gaussianDivisionStepCharge D 0 bit r := by
  have hr0 := memory_double_size r.remainder
  have hr1 := memory_bit_size bit r.remainder
  have hq0 := memory_double_size r.quotient
  have hq1 := memory_bit_size true r.quotient
  simp only [Bool.toNat_true] at hq1
  have hc := memory_succ_size r.rounds
  have hs := Nat.size_le_size (Nat.sub_le (r.remainder + r.remainder + bit.toNat) D)
  by_cases h : D ≤ r.remainder + r.remainder + bit.toNat
  all_goals
    simp [gaussianMemoryDivisionStep, gaussianScanNatAdd, gaussianScanNatSub, h,
      gaussianDivisionAllocated, GaussianDivisionCell.bits]
    dsimp only [gaussianDivisionStepCharge]
    split_ifs <;> omega

private theorem charged_memory_bit (D n : ℕ) (bit : Bool) (hb : n = 0 → bit = true) :
    gaussianChargedNaturalDivision D (Nat.bit bit n) =
      ⟨gaussianDivisionStep D bit (gaussianChargedNaturalDivision D n).value,
        (gaussianChargedNaturalDivision D n).charge +
          gaussianDivisionStepCharge D n bit (gaussianChargedNaturalDivision D n).value⟩ := by
  unfold gaussianChargedNaturalDivision
  rw [Nat.binaryRec_eq bit n (.inr hb)]

private theorem memory_natural_bit (D n : ℕ) (bit : Bool) (hb : n = 0 → bit = true) :
    gaussianMemoryNaturalDivision D (Nat.bit bit n) =
      let r := gaussianMemoryNaturalDivision D n
      let step := gaussianMemoryDivisionStep D bit r.erasure.value
      ⟨⟨step.erasure, r.erasure.charge + gaussianDivisionStepCharge D n bit r.erasure.value⟩,
        r.scanCharge + step.scanCharge + 4 * (n.size + 1),
        [.natural n, .control 5] ++ r.allocations ++ step.allocations⟩ := by
  unfold gaussianMemoryNaturalDivision
  rw [Nat.binaryRec_eq bit n (.inr hb)]

/-- G274: equality includes the legacy charge, not just quotient/remainder. -/
theorem gaussian_memory_natural_erasure (D n : ℕ) :
    (gaussianMemoryNaturalDivision D n).erasure = gaussianChargedNaturalDivision D n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit bit n hb ih =>
    rw [memory_natural_bit D n bit hb]
    dsimp only
    rw [gaussian_memory_division_step_value, ih]
    rw [charged_memory_bit D n bit hb]

/-- G275: local allocation is absorbed by the actual old fees, including
prefix inspection; valid even for the total natural zero-divisor kernel. -/
theorem gaussian_memory_natural_allocation (D n : ℕ) :
    gaussianDivisionAllocated (gaussianMemoryNaturalDivision D n).allocations ≤
      64 * (gaussianChargedNaturalDivision D n).charge := by
  induction n using Nat.binaryRec' with
  | zero => simp [gaussianMemoryNaturalDivision, gaussianChargedNaturalDivision,
      gaussianDivisionAllocated, GaussianDivisionCell.bits]; omega
  | bit bit n hb ih =>
    rw [memory_natural_bit D n bit hb]
    dsimp only
    simp only [gaussian_division_allocated_append, gaussianDivisionAllocated,
      GaussianDivisionCell.bits, Nat.add_zero]
    rw [gaussian_memory_natural_erasure]
    have hs := memory_step_allocation D bit (gaussianChargedNaturalDivision D n).value
    rw [charged_memory_bit D n bit hb]
    dsimp only
    change gaussianDivisionAllocated (gaussianMemoryNaturalDivision D n).allocations ≤
      64 * (gaussianChargedNaturalDivision D n).charge at ih
    dsimp only [gaussianDivisionStepCharge] at hs ⊢
    simp only [Nat.size_zero] at hs
    split_ifs at hs ⊢ <;> omega

/-- The saved prefixes alone force quadratic cumulative storage in this arena,
even when the quotient is tiny. This rules out a hidden linear-space claim. -/
theorem gaussian_memory_natural_prefix_lower (D n : ℕ) :
    n.size * (n.size + 1) ≤
      2 * gaussianDivisionAllocated (gaussianMemoryNaturalDivision D n).allocations := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit bit n hb ih =>
    rw [memory_natural_bit D n bit hb]
    dsimp only
    simp only [gaussian_division_allocated_append, gaussianDivisionAllocated,
      GaussianDivisionCell.bits, Nat.add_zero]
    rw [Nat.size_bit (Nat.bit_ne_zero_iff.mpr hb)]
    nlinarith only [ih]

private theorem memory_negative_correction_size (q : ℕ) :
    (-(q : ℤ) - 1).natAbs.size ≤ q.size + 1 := by
  have he : -(q : ℤ) - 1 = -((q + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [he, Int.natAbs_neg, Int.natAbs_natCast]
  exact memory_succ_size q

private theorem memory_remainder_correction_size (D r : ℕ) :
    ((D : ℤ) - r).natAbs.size ≤ D.size + r.size + 1 := by
  have h := gaussian_integer_add_bits (D : ℤ) (-(r : ℤ)) D.size r.size
    (by simp) (by simp)
  rw [← sub_eq_add_neg] at h
  omega

theorem gaussian_memory_signed_erasure (n : ℤ) (D : ℕ) :
    (gaussianMemorySignedDivision n D).erasure = gaussianChargedSignedDivision n D := by
  by_cases hD : D = 0
  · simp [gaussianMemorySignedDivision, gaussianChargedSignedDivision, hD]
  · simp only [gaussianMemorySignedDivision, gaussianChargedSignedDivision, if_neg hD,
      gaussian_memory_natural_erasure, gaussianScanNatCast, gaussianScanIntNeg, gaussianScanIntSub]
    split_ifs <;> rfl

/-- G276: total signed bridge; proof instruments never run in the producer. -/
theorem gaussian_memory_signed_certificate (n : ℤ) (D : ℕ) :
    let r := gaussianMemorySignedDivision n D
    r.erasure = gaussianChargedSignedDivision n D ∧
    gaussianDivisionAllocated r.allocations ≤ 64 * (gaussianChargedSignedDivision n D).charge := by
  refine ⟨gaussian_memory_signed_erasure n D, ?_⟩
  by_cases hD : D = 0
  · subst D
    simp [gaussianMemorySignedDivision, gaussianChargedSignedDivision,
      gaussianDivisionAllocated, GaussianDivisionCell.bits]
    omega
  have hc := gaussian_natural_division_correct D n.natAbs (Nat.pos_of_ne_zero hD)
  have hm : (gaussianNaturalDivision D n.natAbs).quotient ≤
      D * (gaussianNaturalDivision D n.natAbs).quotient :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hD)
  have hqle : (gaussianNaturalDivision D n.natAbs).quotient ≤ n.natAbs := by
    nlinarith only [hc.1, hm]
  have hrle : (gaussianNaturalDivision D n.natAbs).remainder ≤ n.natAbs := by
    nlinarith only [hc.1]
  have hq := Nat.size_le_size hqle
  have hr := Nat.size_le_size hrle
  have ht : (gaussianNaturalDivision D n.natAbs).rounds.size ≤ n.natAbs.size := by
    rw [hc.2.2]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hqc := memory_negative_correction_size (gaussianNaturalDivision D n.natAbs).quotient
  have hrc := memory_remainder_correction_size D (gaussianNaturalDivision D n.natAbs).remainder
  have ha := gaussian_memory_natural_allocation D n.natAbs
  simp only [gaussianMemorySignedDivision, gaussianChargedSignedDivision, if_neg hD,
    gaussian_memory_natural_erasure, gaussian_charged_natural_value,
    gaussianScanNatCast, gaussianScanIntNeg, gaussianScanIntSub]
  split_ifs <;>
    simp only [gaussian_division_allocated_append, gaussianDivisionAllocated,
      GaussianDivisionCell.bits, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_zero,
      Nat.size_zero, Nat.add_zero] <;> omega

/-- G277: no release trace implies the peak identity; the existing old actual
charge gives the conservative quadratic bound in ORIGINAL input sizes. -/
theorem gaussian_memory_signed_peak (n : ℤ) (D : ℕ) :
    let r := gaussianMemorySignedDivision n D
    let initial := gaussianSignedDivisionInputBits n D
    gaussianDivisionArenaPeak initial r.allocations =
      initial + gaussianDivisionAllocated r.allocations ∧
    initial + gaussianDivisionAllocated r.allocations ≤
      8192 * (n.natAbs.size + D.size + 2) ^ 2 := by
  refine ⟨gaussian_division_arena_peak _ _, ?_⟩
  have ha := (gaussian_memory_signed_certificate n D).2
  have hc := (gaussian_charged_signed_certificate n D).2
  have hs : n.natAbs.size + D.size + 2 ≤ (n.natAbs.size + D.size + 2) ^ 2 := by
    nlinarith
  dsimp only [gaussianSignedDivisionInputBits]
  nlinarith only [ha, hc, hs]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

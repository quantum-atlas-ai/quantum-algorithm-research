module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicMulMemoryModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDivisionMemory
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmetic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Complete-record erasure and actual arena bounds for binary multiplication. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

private theorem mul_memory_double_size (n : ℕ) : (n + n).size ≤ n.size + 1 := by
  have h := gaussian_integer_add_bits (n : ℤ) (n : ℤ) n.size n.size (by simp) (by simp)
  simpa only [← Nat.cast_add, Int.natAbs_natCast, max_self] using h

private theorem mul_memory_add_size (n m : ℕ) : (n + m).size ≤ max n.size m.size + 1 := by
  have h := gaussian_integer_add_bits (n : ℤ) (m : ℤ) n.size m.size (by simp) (by simp)
  simpa only [← Nat.cast_add, Int.natAbs_natCast] using h

private theorem mul_memory_succ_size (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  exact (Nat.size_le_size (by omega : n + 1 ≤ n + n + 1)).trans (by
    by_cases hz : Nat.bit true n = 0
    · simp [Nat.bit] at hz
    · simpa [Nat.bit, two_mul] using (Nat.size_bit hz).le)

private theorem mul_memory_step_allocation (y n : ℕ) (bit : Bool)
    (r : GaussianNaturalMulRun) :
    gaussianDivisionAllocated (gaussianMemoryMulStep y n bit r).allocations ≤
      64 * gaussianMulStepCharge y n bit r := by
  have hd := mul_memory_double_size r.value
  have ha := mul_memory_add_size (r.value + r.value) y
  have hr := mul_memory_succ_size r.rounds
  cases bit <;>
    simp [gaussianMemoryMulStep, gaussianScanNatAdd, gaussianDivisionAllocated,
      GaussianDivisionCell.bits, gaussianMulStepCharge] <;> omega

private theorem mul_memory_natural_bit (x y : ℕ) (bit : Bool) (hb : x = 0 → bit = true) :
    gaussianMemoryNaturalMul (Nat.bit bit x) y =
      let r := gaussianMemoryNaturalMul x y
      let step := gaussianMemoryMulStep y x bit r.erasure
      ⟨step.erasure, r.scanCharge + step.scanCharge + 4 * (x.size + 1),
        [.natural x, .control 5] ++ r.allocations ++ step.allocations⟩ := by
  unfold gaussianMemoryNaturalMul
  rw [Nat.binaryRec_eq bit x (.inr hb)]

private theorem mul_memory_old_bit (x y : ℕ) (bit : Bool) (hb : x = 0 → bit = true) :
    gaussianNaturalMul (Nat.bit bit x) y =
      let r := gaussianNaturalMul x y
      ⟨r.value + r.value + (if bit then y else 0), r.rounds + 1,
        r.charge + gaussianMulStepCharge y x bit r⟩ := by
  unfold gaussianNaturalMul
  rw [Nat.binaryRec_eq bit x (.inr hb)]

/-- G286: includes value, rounds and the complete original charge. -/
theorem gaussian_memory_natural_mul_erasure (x y : ℕ) :
    (gaussianMemoryNaturalMul x y).erasure = gaussianNaturalMul x y := by
  induction x using Nat.binaryRec' with
  | zero => rfl
  | bit bit x hb ih =>
    rw [mul_memory_natural_bit x y bit hb, mul_memory_old_bit x y bit hb]
    dsimp only
    rw [ih]
    cases bit <;> simp [gaussianMemoryMulStep, gaussianScanNatAdd]

/-- G287: every saved prefix and every executed output cell is included. -/
theorem gaussian_memory_natural_mul_allocation (x y : ℕ) :
    gaussianDivisionAllocated (gaussianMemoryNaturalMul x y).allocations ≤
      128 * (gaussianNaturalMul x y).charge := by
  induction x using Nat.binaryRec' with
  | zero => simp [gaussianMemoryNaturalMul, gaussianNaturalMul,
      gaussianDivisionAllocated, GaussianDivisionCell.bits]; omega
  | bit bit x hb ih =>
    rw [mul_memory_natural_bit x y bit hb]
    dsimp only
    simp only [gaussian_division_allocated_append, gaussianDivisionAllocated,
      GaussianDivisionCell.bits, Nat.add_zero]
    rw [gaussian_memory_natural_mul_erasure]
    have hs := mul_memory_step_allocation y x bit (gaussianNaturalMul x y)
    rw [mul_memory_old_bit x y bit hb]
    dsimp only
    dsimp only [gaussianMulStepCharge] at hs ⊢
    split_ifs at hs ⊢ <;> omega

/-- Complete signed record, including the legacy charge and radix rounds. -/
theorem gaussian_memory_signed_mul_erasure (x y : ℤ) :
    (gaussianMemorySignedMul x y).erasure = gaussianSignedMul x y := by
  simp only [gaussianMemorySignedMul, gaussian_memory_natural_mul_erasure,
    gaussianSignedMul, gaussianScanNatCast, gaussianScanIntNeg]
  split_ifs <;> simp_all

/-- The source-memory consumer's allocation bridge, with no word-size premise. -/
theorem gaussian_memory_signed_mul_allocation (x y : ℤ) :
    gaussianDivisionAllocated (gaussianMemorySignedMul x y).allocations ≤
      256 * (gaussianSignedMul x y).charge := by
  have hc := gaussian_natural_mul_value x.natAbs y.natAbs
  have hp : (gaussianNaturalMul x.natAbs y.natAbs).value.size ≤
      x.natAbs.size + y.natAbs.size := by
    rw [hc.1]
    have h := gaussian_integer_mul_bits (x.natAbs : ℤ) (y.natAbs : ℤ)
      x.natAbs.size y.natAbs.size
      (by simpa only [Int.natAbs_natCast] using le_refl x.natAbs.size)
      (by simpa only [Int.natAbs_natCast] using le_refl y.natAbs.size)
    simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h
  have hr : (gaussianNaturalMul x.natAbs y.natAbs).rounds.size ≤ x.natAbs.size := by
    rw [hc.2]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have ha := gaussian_memory_natural_mul_allocation x.natAbs y.natAbs
  simp only [gaussianMemorySignedMul, gaussian_memory_natural_mul_erasure,
    gaussianSignedMul, gaussianScanNatCast, gaussianScanIntNeg]
  split_ifs <;>
    simp only [gaussian_division_allocated_append, gaussianDivisionAllocated,
      GaussianDivisionCell.bits, Int.natAbs_neg, Int.natAbs_natCast,
      Nat.add_zero] <;> omega

/-- G288: full signed erasure AND the cumulative allocation bound. -/
theorem gaussian_memory_signed_mul_certificate (x y : ℤ) :
    let r := gaussianMemorySignedMul x y
    r.erasure = gaussianSignedMul x y ∧
    gaussianDivisionAllocated r.allocations ≤ 256 * (gaussianSignedMul x y).charge :=
  ⟨gaussian_memory_signed_mul_erasure x y, gaussian_memory_signed_mul_allocation x y⟩

/-- G289: the actual no-release peak, including initial signed input cells. -/
theorem gaussian_memory_signed_mul_peak (x y : ℤ) :
    let r := gaussianMemorySignedMul x y
    let initial := gaussianSignedMulInputBits x y
    gaussianDivisionArenaPeak initial r.allocations =
      initial + gaussianDivisionAllocated r.allocations ∧
    initial + gaussianDivisionAllocated r.allocations ≤
      32768 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 := by
  refine ⟨gaussian_division_arena_peak _ _, ?_⟩
  have ha := gaussian_memory_signed_mul_allocation x y
  have hc := (gaussian_signed_mul_certificate x y).2.2
  have hs : x.natAbs.size + y.natAbs.size + 4 ≤
      2 * (x.natAbs.size + y.natAbs.size + 2)^2 := by nlinarith
  dsimp only [gaussianSignedMulInputBits]
  nlinarith only [ha, hc, hs]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

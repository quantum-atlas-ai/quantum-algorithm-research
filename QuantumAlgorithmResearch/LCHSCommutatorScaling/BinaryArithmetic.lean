import QuantumAlgorithmResearch.LCHSCommutatorScaling.BinaryArithmeticModel
import Mathlib.Tactic
/-! Correctness and bounds for the actual binary-clause visit ledger.
Every copy and carry in the executable model contributes to this ledger.
These results do not identify clause visits with a machine bit-time model. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

private theorem binary_copy_value (a : PosNum) :
    (countedBinaryCopy a).value = a := by
  induction a <;> simp_all [countedBinaryCopy]

private theorem binary_copy_visits (a : PosNum) :
    (countedBinaryCopy a).visits = a.natSize := by
  induction a <;> simp_all [countedBinaryCopy, PosNum.natSize]

private theorem binary_succ_value (a : PosNum) :
    (countedBinarySucc a).value = PosNum.succ a := by
  induction a <;> simp_all [countedBinarySucc, binary_copy_value, PosNum.succ]

private theorem binary_succ_visits (a : PosNum) :
    (countedBinarySucc a).visits = a.natSize := by
  induction a <;> simp_all [countedBinarySucc, binary_copy_visits, PosNum.natSize]

private theorem binary_add_value (a b : PosNum) :
    (countedBinaryAdd a b).value = a + b := by
  induction a generalizing b with
  | one =>
      change (countedBinarySucc b).value = 1 + b
      rw [binary_succ_value, PosNum.one_add]
  | bit0 a ih =>
      cases b <;> simp only [countedBinaryAdd, binary_succ_value, ih] <;> rfl
  | bit1 a ih =>
      cases b <;> simp only [countedBinaryAdd, binary_succ_value, ih] <;> rfl

private theorem binary_succ_width (a : PosNum) :
    (PosNum.succ a).natSize ≤ a.natSize + 1 := by
  induction a <;> simp_all [PosNum.succ, PosNum.natSize]

private theorem binary_add_width (a b : PosNum) :
    (a + b).natSize ≤ a.natSize + b.natSize := by
  induction a generalizing b with
  | one =>
      change (1 + b).natSize ≤ 1 + b.natSize
      rw [PosNum.one_add]
      simpa only [Nat.add_comm] using binary_succ_width b
  | bit0 a ih =>
      cases b with
      | one =>
          change (PosNum.bit0 a + 1).natSize ≤ (PosNum.bit0 a).natSize + 1
          rw [PosNum.add_one]
          exact binary_succ_width (.bit0 a)
      | bit0 b =>
          have h := ih b
          change (a + b).natSize + 1 ≤ (a.natSize + 1) + (b.natSize + 1)
          omega
      | bit1 b =>
          have h := ih b
          change (a + b).natSize + 1 ≤ (a.natSize + 1) + (b.natSize + 1)
          omega
  | bit1 a ih =>
      cases b with
      | one =>
          change (PosNum.bit1 a + 1).natSize ≤ (PosNum.bit1 a).natSize + 1
          rw [PosNum.add_one]
          exact binary_succ_width (.bit1 a)
      | bit0 b =>
          have h := ih b
          change (a + b).natSize + 1 ≤ (a.natSize + 1) + (b.natSize + 1)
          omega
      | bit1 b =>
          have h := ih b
          have hs := binary_succ_width (a + b)
          change (PosNum.succ (a + b)).natSize + 1 ≤
            (a.natSize + 1) + (b.natSize + 1)
          omega

private theorem binary_square_gap (s : ℕ) : s^2 + 1 ≤ (s + 2)^2 := by
  ring_nf
  omega

private theorem binary_add_visits (a b : PosNum) :
    (countedBinaryAdd a b).visits ≤ (a.natSize + b.natSize + 1)^2 := by
  induction a generalizing b with
  | one =>
      simp only [countedBinaryAdd, binary_succ_visits, PosNum.natSize]
      nlinarith
  | bit0 a ih =>
      cases b with
      | one =>
          simp only [countedBinaryAdd, binary_succ_visits, PosNum.natSize]
          nlinarith
      | bit0 b =>
          have h := ih b
          simp only [countedBinaryAdd, PosNum.natSize, Nat.succ_eq_add_one]
          calc
            _ ≤ (a.natSize + b.natSize + 1)^2 + 1 := Nat.add_le_add_right h 1
            _ ≤ (a.natSize + b.natSize + 1 + 2)^2 := binary_square_gap _
            _ = _ := by ring
      | bit1 b =>
          have h := ih b
          simp only [countedBinaryAdd, PosNum.natSize, Nat.succ_eq_add_one]
          calc
            _ ≤ (a.natSize + b.natSize + 1)^2 + 1 := Nat.add_le_add_right h 1
            _ ≤ (a.natSize + b.natSize + 1 + 2)^2 := binary_square_gap _
            _ = _ := by ring
  | bit1 a ih =>
      cases b with
      | one =>
          simp only [countedBinaryAdd, binary_succ_visits, PosNum.natSize]
          nlinarith
      | bit0 b =>
          have h := ih b
          simp only [countedBinaryAdd, PosNum.natSize, Nat.succ_eq_add_one]
          calc
            _ ≤ (a.natSize + b.natSize + 1)^2 + 1 := Nat.add_le_add_right h 1
            _ ≤ (a.natSize + b.natSize + 1 + 2)^2 := binary_square_gap _
            _ = _ := by ring
      | bit1 b =>
          have h := ih b
          have hc : (countedBinarySucc (countedBinaryAdd a b).value).visits ≤
              a.natSize + b.natSize := by
            rw [binary_succ_visits, binary_add_value]
            exact binary_add_width a b
          simp only [countedBinaryAdd, PosNum.natSize, Nat.succ_eq_add_one]
          nlinarith

private theorem binary_mul_value (a b : PosNum) :
    (countedBinaryMul a b).value = a * b := by
  induction b with
  | one =>
      change (countedBinaryCopy a).value = a
      exact binary_copy_value a
  | bit0 b ih =>
      change PosNum.bit0 (countedBinaryMul a b).value = PosNum.bit0 (a * b)
      rw [ih]
  | bit1 b ih =>
      change (countedBinaryAdd (.bit0 (countedBinaryMul a b).value) a).value =
        (a * b).bit0 + a
      rw [binary_add_value, ih]

private theorem binary_mul_width (a b : PosNum) :
    (a * b).natSize ≤ a.natSize + b.natSize := by
  simp only [PosNum.natSize_to_nat, PosNum.mul_to_nat]
  rw [Nat.size_le, pow_add]
  exact mul_lt_mul'' (Nat.lt_size_self (a : ℕ)) (Nat.lt_size_self (b : ℕ))
    (Nat.zero_le _) (Nat.zero_le _)

/-- The extra factor is the actual number of multiplier bits. -/
private theorem binary_mul_visits_aux (a b : PosNum) :
    (countedBinaryMul a b).visits ≤
      8 * b.natSize * (a.natSize + b.natSize + 1)^2 := by
  induction b with
  | one =>
      simp only [countedBinaryMul, binary_copy_visits, PosNum.natSize]
      nlinarith
  | bit0 b ih =>
      have hp : (a.natSize + b.natSize + 1)^2 ≤
          (a.natSize + b.natSize + 2)^2 := Nat.pow_le_pow_left (by omega) 2
      have h := ih.trans (Nat.mul_le_mul_left (8 * b.natSize) hp)
      simp only [countedBinaryMul, PosNum.natSize]
      nlinarith
  | bit1 b ih =>
      have hp : (a.natSize + b.natSize + 1)^2 ≤
          (a.natSize + b.natSize + 2)^2 := Nat.pow_le_pow_left (by omega) 2
      have h := ih.trans (Nat.mul_le_mul_left (8 * b.natSize) hp)
      have hw : (countedBinaryMul a b).value.natSize ≤ a.natSize + b.natSize := by
        rw [binary_mul_value]
        exact binary_mul_width a b
      have ha := binary_add_visits (.bit0 (countedBinaryMul a b).value) a
      have hain : (PosNum.bit0 (countedBinaryMul a b).value).natSize + a.natSize + 1 ≤
          2 * (a.natSize + b.natSize + 2) := by
        simp only [PosNum.natSize]
        omega
      have ha' := ha.trans (Nat.pow_le_pow_left hain 2)
      simp only [countedBinaryMul, PosNum.natSize]
      nlinarith

private theorem binary_mul_visits (a b : PosNum) :
    (countedBinaryMul a b).visits ≤ 8 * (a.natSize + b.natSize + 1)^3 := by
  calc
    _ ≤ 8 * b.natSize * (a.natSize + b.natSize + 1)^2 := binary_mul_visits_aux a b
    _ ≤ 8 * (a.natSize + b.natSize + 1) * (a.natSize + b.natSize + 1)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (by omega))
    _ = _ := by ring

/-- G46: exact binary-copy/carry visits, arithmetic semantics, and a shared
quadratic/cubic bound on the actual recursive work. -/
theorem counted_binary_arithmetic_work :
    (∀ a : PosNum, (countedBinaryCopy a).value = a ∧
      (countedBinaryCopy a).visits = a.natSize ∧
      (countedBinarySucc a).value = PosNum.succ a ∧
      (countedBinarySucc a).visits = a.natSize) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ a b : PosNum,
      (countedBinaryAdd a b).value = a + b ∧
      ((countedBinaryAdd a b).value : ℕ) = (a : ℕ) + (b : ℕ) ∧
      (countedBinaryAdd a b).visits ≤ C * (a.natSize + b.natSize + 1)^2 ∧
      (countedBinaryMul a b).value = a * b ∧
      ((countedBinaryMul a b).value : ℕ) = (a : ℕ) * (b : ℕ) ∧
      (countedBinaryMul a b).visits ≤ C * (a.natSize + b.natSize + 1)^3) := by
  refine ⟨?_, 8, by decide, ?_⟩
  · intro a
    exact ⟨binary_copy_value a, binary_copy_visits a,
      binary_succ_value a, binary_succ_visits a⟩
  · intro a b
    refine ⟨binary_add_value a b, ?_, ?_, binary_mul_value a b, ?_, binary_mul_visits a b⟩
    · rw [binary_add_value, PosNum.add_to_nat]
    · have h := binary_add_visits a b
      omega
    · rw [binary_mul_value, PosNum.mul_to_nat]

end QuantumAlgorithmResearch.LCHSCommutatorScaling

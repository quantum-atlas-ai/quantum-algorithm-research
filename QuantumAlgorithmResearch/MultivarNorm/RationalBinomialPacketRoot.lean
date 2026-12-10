module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketData
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-! # Executed binary square-root trials for the integer packet producer

Trial count and operand widths are certified. No runtime for Lean's arbitrary-precision
primitive operations is assumed or claimed here.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem half_pow (k : ℕ) : 2^(k+1)/2 = 2^k := by
  rw [pow_succ,Nat.mul_div_left]
  decide

private theorem run_length (n k a p : ℕ) : (binomialSqrtRun n k a p).2.length = k := by
  induction k generalizing a p with
  | zero => rfl
  | succ k ih => simp only [binomialSqrtRun,List.length_cons,ih]

private theorem run_root (n k a : ℕ) (hlo : a*a ≤ n) (hhi : n < (a+2^k)*(a+2^k)) :
    (binomialSqrtRun n k a (2^k)).1 = Nat.sqrt n := by
  induction k generalizing a with
  | zero =>
    apply Nat.eq_sqrt.mpr
    simpa only [binomialSqrtRun,pow_zero] using And.intro hlo hhi
  | succ k ih =>
    simp only [binomialSqrtRun,half_pow]
    by_cases hc : (a+2^k)*(a+2^k) ≤ n
    · rw [if_pos hc]
      apply ih _ hc
      have he : a+2^(k+1) = (a+2^k)+2^k := by rw [pow_succ]; ring
      simpa only [he] using hhi
    · rw [if_neg hc]
      exact ih _ hlo (by omega)

private theorem run_trials (n k a w : ℕ) (hb : a+2^k ≤ 2^w) :
    ∀ t ∈ (binomialSqrtRun n k a (2^k)).2,
      t.square = t.candidate*t.candidate ∧ t.bit ≤ 2^w ∧
      t.candidate ≤ 2^w ∧ t.square ≤ (2^w)^2 := by
  induction k generalizing a with
  | zero => simp [binomialSqrtRun]
  | succ k ih =>
    have hp : a+2^k+2^k = a+2^(k+1) := by rw [pow_succ]; ring
    have ha : a+2^k ≤ 2^w :=
      (Nat.le_add_right (a+2^k) (2^k)).trans (hp ▸ hb)
    have hbit : 2^k ≤ 2^w := (Nat.le_add_left (2^k) a).trans ha
    have hsq : (a+2^k)*(a+2^k) ≤ (2^w)^2 := by
      simpa only [pow_two] using Nat.mul_self_le_mul_self ha
    have hb' : (if (a+2^k)*(a+2^k) ≤ n then a+2^k else a)+2^k ≤ 2^w := by
      split_ifs
      · rw [hp]; exact hb
      · exact ha
    intro t ht
    simp only [binomialSqrtRun,half_pow,List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨rfl,hbit,ha,hsq⟩
    · exact ih _ hb' t ht

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Exact floor root with a real executed trace and logarithmic-width operands. -/
theorem binomial_binary_sqrt (n : ℕ) :
    (binomialBinarySqrt n).1 = Nat.sqrt n ∧
    (binomialBinarySqrt n).2.length = n.size ∧
    ∀ t ∈ (binomialBinarySqrt n).2,
      t.square = t.candidate*t.candidate ∧ t.bit.size ≤ n.size+1 ∧
      t.candidate.size ≤ n.size+1 ∧ t.square.size ≤ 2*n.size+1 := by
  have hhi : n < (0+2^n.size)*(0+2^n.size) := by
    simpa only [zero_add] using (Nat.lt_size_self n).trans_le (Nat.le_mul_self (2^n.size))
  have hroot := run_root n n.size 0 (by simp) hhi
  have htrial := run_trials n n.size 0 n.size (by simp)
  simp only [binomialBinarySqrt,Nat.shiftLeft_eq,one_mul]
  refine ⟨hroot,run_length _ _ _ _,?_⟩
  intro t ht
  obtain ⟨hs,hb,hc,hq⟩ := htrial t ht
  have hb' := Nat.size_le_size hb
  have hc' := Nat.size_le_size hc
  have hq' := Nat.size_le_size hq
  rw [Nat.size_pow] at hb' hc'
  rw [← pow_mul,Nat.size_pow] at hq'
  exact ⟨hs,hb',hc',by omega⟩

/-- This changes the root execution, not the saved integers or their interpretation. -/
theorem binomial_integer_packet_binary (A B : ℤ) (D N : ℕ) :
    (binomialIntegerPacketBinary A B D N).1 = binomialIntegerPacket A B D N ∧
    (binomialIntegerPacketBinary A B D N).2.length =
      (⌊(1-rationalBinomialComplexSquare (binomialCommonInput A B D))*(N : ℚ)^2⌋₊).size := by
  have h := binomial_binary_sqrt
    ⌊(1-rationalBinomialComplexSquare (binomialCommonInput A B D))*(N : ℚ)^2⌋₊
  constructor
  · simp only [binomialIntegerPacketBinary,binomialIntegerPacket,binomialPacketRoot,h.1]
  · exact h.2.1

/-- The same backend can replace the lower-root primitive in source certificates exactly. -/
theorem binomial_binary_sqrt_down (q : ℚ) (N : ℕ) :
    ((binomialBinarySqrt ⌊q*(N : ℚ)^2⌋₊).1 : ℚ)/N = rationalBinomialSqrtDown q N := by
  rw [(binomial_binary_sqrt _).1]
  rfl

end QuantumAlgorithmResearch.MultivarNorm

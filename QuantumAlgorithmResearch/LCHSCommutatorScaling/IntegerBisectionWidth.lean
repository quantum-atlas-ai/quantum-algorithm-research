import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerBisectionModel
import Mathlib.Tactic
/-! The work envelopes used by the actual integer kernels have linear binary
width in their integer inputs and precision. This is still a data-width bound,
not a conversion of integer-call counts into primitive machine time. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- Both the bracket and payoff envelopes have linear input/precision width. -/
theorem integer_dyadic_work_bound_width (N : ℤ) (D k : ℕ) :
    (integerDyadicWorkBound N D k).size ≤ N.natAbs.size + D.size + 2*k + 7 ∧
    (2 * integerDyadicWorkBound N D k).size ≤ N.natAbs.size + D.size + 2*k + 8 := by
  let w := N.natAbs.size + D.size
  have hn : N.natAbs ≤ 2^w := by
    exact (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  have hd : D ≤ 2^w := by
    exact (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  have hp : 1 ≤ (2 : ℕ)^w := Nat.one_le_pow w 2 (by decide)
  have hbase : N.natAbs + D + 2 ≤ 2^(w+2) := by
    rw [pow_add]
    norm_num
    omega
  have hpow : (4 : ℕ)^(k+2) = 2^(2*(k+2)) := by
    rw [show (4 : ℕ) = 2^2 by decide, pow_mul]
  have hA : integerDyadicWorkBound N D k ≤ 2^(w+2*k+6) := by
    dsimp [integerDyadicWorkBound]
    calc
      _ ≤ 2^(w+2) * 4^(k+2) := Nat.mul_le_mul_right _ hbase
      _ = 2^(w+2*k+6) := by rw [hpow, ← pow_add]; congr 1 <;> omega
  have hB : 2 * integerDyadicWorkBound N D k ≤ 2^(w+2*k+7) := by
    calc
      _ ≤ 2 * 2^(w+2*k+6) := Nat.mul_le_mul_left 2 hA
      _ = 2^(w+2*k+7) := by
        rw [show w+2*k+7 = (w+2*k+6)+1 by omega]
        conv_rhs => rw [pow_succ]
        exact Nat.mul_comm _ _
  have hAw := Nat.size_le_size hA
  have hBw := Nat.size_le_size hB
  rw [Nat.size_pow] at hAw hBw
  dsimp [w] at hAw hBw
  constructor <;> omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling

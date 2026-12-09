import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGRootData
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! integration candidate. Accuracy of the actual Frozen
greedy recurrence `booleanRootApprox`, without replacing it by Nat.sqrt or
division followed by Nat.sqrt. The native graph connection is the existing
Frozen theorem `boolean_root_value`. The strict upper grid inequality needs
A < D; in particular it is false at k = 0 when A = D. -/

namespace QuantumAlgorithmResearch.RitzQuantumAccess.BooleanRootAccuracy

set_option autoImplicit false

/-- The recurrence appends one bit, so its output fits k bits for all inputs,
even outside the physical range A < D. -/
theorem nat_word_bound (A D k : ℕ) : booleanRootApprox A D k < 2^k := by
  induction k with
  | zero => simp [booleanRootApprox]
  | succ k ih =>
    rw [booleanRootApprox,pow_succ]
    split_ifs <;> omega

/-- Exact strict grid bracket for the actual greedy recurrence. A < D already
implies D > 0, so no redundant positivity hypothesis is required here. -/
theorem nat_square_bracket (A D k : ℕ) (hA : A < D) :
    (booleanRootApprox A D k)^2*D ≤ A*2^(2*k) ∧
      A*2^(2*k) < (booleanRootApprox A D k+1)^2*D := by
  induction k with
  | zero => simpa [booleanRootApprox] using hA
  | succ k ih =>
    have hpow : (2 : ℕ)^(2*(k+1))=4*2^(2*k) := by
      rw [show 2*(k+1)=2*k+2 by omega,pow_add]
      ring
    by_cases hc : (2*booleanRootApprox A D k+1)^2*D ≤ A*2^(2*(k+1))
    · simp only [booleanRootApprox,if_pos hc]
      refine ⟨hc,?_⟩
      have hu := Nat.mul_lt_mul_of_pos_left ih.2 (by decide : 0 < 4)
      rw [hpow]
      nlinarith only [hu]
    · simp only [booleanRootApprox,if_neg hc]
      refine ⟨?_,Nat.lt_of_not_ge hc⟩
      have hl := Nat.mul_le_mul_left 4 ih.1
      rw [hpow]
      nlinarith only [hl]

private theorem real_error_of_square_bracket (A D r k : ℕ) (hD : 0 < D)
    (hlo : r^2*D ≤ A*2^(2*k)) (hhi : A*2^(2*k) < (r+1)^2*D) :
    0 ≤ Real.sqrt ((A : ℝ)/D)-(r : ℝ)/(2 : ℝ)^k ∧
      Real.sqrt ((A : ℝ)/D)-(r : ℝ)/(2 : ℝ)^k < 1/(2 : ℝ)^k := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hd : (0 : ℝ) < (2 : ℝ)^k := by positivity
  have hpow : (2 : ℝ)^(2*k)=((2 : ℝ)^k)^2 := by
    rw [show 2*k=k*2 by omega,pow_mul]
  have hloR : (r : ℝ)^2*(D : ℝ) ≤ (A : ℝ)*((2 : ℝ)^k)^2 := by
    rw [← hpow]
    exact_mod_cast hlo
  have hhiR : (A : ℝ)*((2 : ℝ)^k)^2 < ((r : ℝ)+1)^2*(D : ℝ) := by
    rw [← hpow]
    exact_mod_cast hhi
  let L : ℝ := (r : ℝ)/(2 : ℝ)^k
  let U : ℝ := ((r : ℝ)+1)/(2 : ℝ)^k
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hU : 0 < U := by dsimp only [U]; positivity
  have hAD : 0 ≤ (A : ℝ)/D := div_nonneg (Nat.cast_nonneg A) hDR.le
  have hLsq : L^2 ≤ (A : ℝ)/D := by
    dsimp only [L]
    rw [div_pow]
    exact (div_le_div_iff₀ (pow_pos hd 2) hDR).mpr hloR
  have hUsq : (A : ℝ)/D < U^2 := by
    dsimp only [U]
    rw [div_pow]
    exact (div_lt_div_iff₀ hDR (pow_pos hd 2)).mpr hhiR
  have hbelow : L ≤ Real.sqrt ((A : ℝ)/D) := (Real.le_sqrt hL hAD).mpr hLsq
  have habove : Real.sqrt ((A : ℝ)/D) < U := (Real.sqrt_lt hAD hU.le).mpr hUsq
  have hwidth : U-L=1/(2 : ℝ)^k := by dsimp only [U,L]; ring
  change 0 ≤ Real.sqrt ((A : ℝ)/D)-L ∧
    Real.sqrt ((A : ℝ)/D)-L < 1/(2 : ℝ)^k
  exact ⟨sub_nonneg.mpr hbelow,by linarith only [habove,hwidth]⟩

/-- Real inward error for the same actual recurrence, with its original
natural numerator and denominator. The upper bound is strict, including
A = 0 and k = 0. -/
theorem real_error (A D k : ℕ) (hD : 0 < D) (hA : A < D) :
    0 ≤ Real.sqrt ((A : ℝ)/D)-(booleanRootApprox A D k : ℝ)/(2 : ℝ)^k ∧
      Real.sqrt ((A : ℝ)/D)-(booleanRootApprox A D k : ℝ)/(2 : ℝ)^k <
        1/(2 : ℝ)^k := by
  have hb := nat_square_bracket A D k hA
  exact real_error_of_square_bracket A D (booleanRootApprox A D k) k hD hb.1 hb.2

end QuantumAlgorithmResearch.RitzQuantumAccess.BooleanRootAccuracy

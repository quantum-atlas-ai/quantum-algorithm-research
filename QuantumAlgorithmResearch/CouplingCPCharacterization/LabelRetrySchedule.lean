import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelRetryError
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Actual compiler layout and geometric retry error -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Matrix
open scoped BigOperators Classical

/-- The exact bit-length selected by the emitter fits n and has failure
probability strictly below one half, including the empty one-site label. -/
theorem labelBits_bounds (n : ℕ) (hn : 0 < n) :
    n ≤ 2 ^ labelBits n ∧ 2 ^ labelBits n < 2 * n := by
  constructor
  · have h := Nat.lt_size_self (n - 1)
    change n ≤ 2 ^ (n - 1).size
    omega
  · cases hq : (n - 1).size with
    | zero =>
      have hz := Nat.size_eq_zero.mp hq
      simp only [labelBits, hq, pow_zero]
      omega
    | succ q =>
      have hp : 2 ^ q ≤ n - 1 := Nat.lt_size.mp (by omega)
      simp only [labelBits, hq, pow_succ]
      omega

theorem labelRetry_failure_lt_half (n : ℕ) (hn : 0 < n) :
    let M := 2 ^ labelBits n
    0 ≤ ((M - n : ℕ) : ℝ) / (M : ℝ) ∧
      ((M - n : ℕ) : ℝ) / (M : ℝ) < (1 / 2 : ℝ) := by
  obtain ⟨hfit, hlt⟩ := labelBits_bounds n hn
  have hM : (0 : ℝ) < ((2 ^ labelBits n : ℕ) : ℝ) := by positivity
  dsimp only
  constructor
  · positivity
  · rw [Nat.cast_sub hfit]
    apply (div_lt_iff₀ hM).mpr
    have hh : (((2 ^ labelBits n : ℕ)) : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hlt
    linarith

/-- The actual emitter's positions and actual program, on every injective
clean logical frame and every finite raw/reference input. No layout, source
or final-error certificate is supplied by the caller. -/
theorem compiler_label_reference_error (n degree k : ℕ) (hn : 0 < n) (hk : 0 < k)
    {D r : ℕ} (basis : Fin D → Reg (compilerQubits n (labelBits n) degree))
    (hb : Function.Injective basis)
    (hl : ∀ s i, basis s (compilerLabelWire n (labelBits n) degree i) = false)
    (hf : ∀ s, basis s (compilerFlag n (labelBits n) degree) = false)
    (hc : ∀ s w, w ∈ compilerWork n (labelBits n) degree → basis s w = false)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    (1 / 2 : ℝ) * Matrix.traceNorm
        (tensorLeft (labelQuantumMap (compilerLabelProgram n degree k)) (labelRawFrame basis X) -
          labelUniformRawFrame (compilerLabelWire n (labelBits n) degree) basis n X) ≤
      (1 / 2 : ℝ) ^ k * Matrix.traceNorm X := by
  let q := labelBits n
  let label := compilerLabelWire n q degree
  let flag := compilerFlag n q degree
  let work := compilerWork n q degree
  have hi : Function.Injective label := by
    intro i j hij
    apply Fin.ext
    have hval := congrArg Fin.val hij
    dsimp [label, compilerLabelWire] at hval
    omega
  obtain ⟨hd, hw⟩ := compiler_label_layout n q degree
  have he := labelRetryProgram_reference_error label hi flag work hd hw n hn
    (labelBits_bounds n hn).1 k hk basis hb hl hf hc X
  rw [labelRetryChannel_map] at he
  change (1 / 2 : ℝ) * Matrix.traceNorm
      (tensorLeft (labelQuantumMap (compilerLabelProgram n degree k)) (labelRawFrame basis X) -
        labelUniformRawFrame label basis n X) ≤
    ((((2 ^ q - n : ℕ)) : ℝ) / (((2 ^ q : ℕ)) : ℝ)) ^ k * Matrix.traceNorm X at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (Matrix.traceNorm_nonneg X))
  exact pow_le_pow_left₀ (labelRetry_failure_lt_half n hn).1
    (le_of_lt (labelRetry_failure_lt_half n hn).2) k

/-- Python's exact `K + (m-1).bit_length() + 3` retry count. -/
def labelRetryCount (m K : ℕ) : ℕ := K + labelBits m + 3

theorem labelRetryCount_budget (m K : ℕ) (hm : 0 < m) :
    (m : ℝ) * (1 / 2 : ℝ) ^ labelRetryCount m K ≤ (1 / 2 : ℝ) ^ K / 8 := by
  have hfit : (m : ℝ) ≤ (2 : ℝ) ^ labelBits m := by
    exact_mod_cast (labelBits_bounds m hm).1
  have hcancel : (2 : ℝ) ^ labelBits m * (1 / 2 : ℝ) ^ labelBits m = 1 := by
    rw [← mul_pow]
    norm_num
  have hh := mul_le_mul_of_nonneg_right hfit (show 0 ≤ (1 / 2 : ℝ) ^ labelBits m by positivity)
  rw [hcancel] at hh
  have hs := mul_le_mul_of_nonneg_right hh (show 0 ≤ (1 / 2 : ℝ) ^ K / 8 by positivity)
  simpa [labelRetryCount, pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num,
    mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hs

/-- The requested precision schedule pays a total scalar retry-error budget.
This is m times the one-step error, not an asserted whole-graph iteration law. -/
theorem compiler_label_precision_error (n degree m K : ℕ) (hn : 0 < n) (hm : 0 < m)
    {D r : ℕ} (basis : Fin D → Reg (compilerQubits n (labelBits n) degree))
    (hb : Function.Injective basis)
    (hl : ∀ s i, basis s (compilerLabelWire n (labelBits n) degree i) = false)
    (hf : ∀ s, basis s (compilerFlag n (labelBits n) degree) = false)
    (hc : ∀ s w, w ∈ compilerWork n (labelBits n) degree → basis s w = false)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    (m : ℝ) * ((1 / 2 : ℝ) * Matrix.traceNorm
        (tensorLeft (labelQuantumMap (compilerLabelProgram n degree (labelRetryCount m K)))
          (labelRawFrame basis X) -
            labelUniformRawFrame (compilerLabelWire n (labelBits n) degree) basis n X)) ≤
      ((1 / 2 : ℝ) ^ K / 8) * Matrix.traceNorm X := by
  have hk : 0 < labelRetryCount m K := by unfold labelRetryCount; omega
  have he := compiler_label_reference_error n degree (labelRetryCount m K) hn hk basis hb hl hf hc X
  have hs := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hbnd := mul_le_mul_of_nonneg_right (labelRetryCount_budget m K hm)
    (Matrix.traceNorm_nonneg X)
  rw [mul_assoc] at hbnd
  exact hs.trans hbnd

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

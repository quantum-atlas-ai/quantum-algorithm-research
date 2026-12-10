import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelFrameNorm
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Actual bounded label retry: arbitrary-reference trace error

The input and target norms are derived from clean physical basis addresses.
No final error or isometry certificate is assumed.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Matrix
open scoped BigOperators Classical

/-- Exact failure factor in the actual record-forgotten output difference. -/
theorem labelRetryProgram_reference_difference {q D N r : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 2 ^ q)
    (k : ℕ) (hk : 0 < k) (basis : Fin D → Reg N)
    (hl : ∀ s i, basis s (label i) = false) (hf : ∀ s, basis s flag = false)
    (hc : ∀ s w, w ∈ work → basis s w = false)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    let f : ℝ := ((2 ^ q - n : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)
    tensorLeft (labelRetryChannel label flag work hd hw n k).map (labelRawFrame basis X) -
        labelUniformRawFrame label basis n X =
      ((f ^ k : ℝ) : ℂ) • (labelRawFrame basis X - labelUniformRawFrame label basis n X) := by
  rw [labelRetryChannel_map, labelRetryProgram_raw_reference label hinj flag work hd hw
    n hn0 hn k hk basis hl hf hc X]
  push_cast
  module

/-- Half trace-norm error on arbitrary raw logical/reference input. The
injective clean basis premise is used to derive both frame norm identities. -/
theorem labelRetryProgram_reference_error {q D N r : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 2 ^ q)
    (k : ℕ) (hk : 0 < k) (basis : Fin D → Reg N) (hb : Function.Injective basis)
    (hl : ∀ s i, basis s (label i) = false) (hf : ∀ s, basis s flag = false)
    (hc : ∀ s w, w ∈ work → basis s w = false)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    let f : ℝ := ((2 ^ q - n : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)
    (1 / 2 : ℝ) * Matrix.traceNorm
        (tensorLeft (labelRetryChannel label flag work hd hw n k).map (labelRawFrame basis X) -
          labelUniformRawFrame label basis n X) ≤ f ^ k * Matrix.traceNorm X := by
  let f : ℝ := ((2 ^ q - n : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)
  have hδ : 0 ≤ f ^ k := pow_nonneg (by positivity) k
  rw [labelRetryProgram_reference_difference label hinj flag work hd hw n hn0 hn k hk basis hl hf hc X,
    Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
  have ht := Matrix.traceNorm_add_le (labelRawFrame basis X) (-labelUniformRawFrame label basis n X)
  rw [Matrix.traceNorm_neg, labelRawFrame_traceNorm basis hb,
    labelUniformRawFrame_traceNorm label hinj basis hb hl n hn0 hn] at ht
  have hm := mul_le_mul_of_nonneg_left ht hδ
  change (1 / 2 : ℝ) * (f ^ k * Matrix.traceNorm
    (labelRawFrame basis X - labelUniformRawFrame label basis n X)) ≤ _
  rw [sub_eq_add_neg]
  nlinarith

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

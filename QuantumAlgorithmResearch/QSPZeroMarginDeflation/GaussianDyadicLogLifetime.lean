import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLoopLifetimeBounds
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivisionLifetime
set_option backward.isDefEq.respectTransparency false
/-! Actual final primitives, sequential composition and whole-record erasure. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_scan_int_mul_live_previous (x y : ℤ) :
    (gaussianScanIntMulLive x y).previous = gaussianScanIntMul x y := by
  simp only [gaussianScanIntMulLive, gaussianScanIntMul, gaussian_signed_mul_live_previous]

theorem gaussian_scan_int_div_live_previous (x : ℤ) (D : ℕ) :
    (gaussianScanIntDivLive x D).previous = gaussianScanIntDiv x D := by
  simp only [gaussianScanIntDivLive, gaussianScanIntDiv, gaussian_signed_division_live_previous]

theorem gaussian_scan_int_mul_live_peak (x y : ℤ) :
    (gaussianScanIntMulLive x y).peak ≤ 128 * (x.natAbs.size + y.natAbs.size + 4) ^ 2 := by
  have hp := (gaussian_signed_mul_live_certificate x y).2
  have hm := gaussian_integer_mul_bits x y x.natAbs.size y.natAbs.size (le_refl _) (le_refl _)
  have hv : (gaussianSignedMulLive x y).previous.value.natAbs.size ≤ x.natAbs.size + y.natAbs.size := by
    rw [gaussian_signed_mul_live_previous, (gaussian_signed_mul_certificate _ _).1]; exact hm
  dsimp only [gaussianScanIntMulLive]
  apply max_le <;> nlinarith only [hp, hv, Nat.zero_le x.natAbs.size, Nat.zero_le y.natAbs.size]

theorem gaussian_scan_int_div_live_peak (x : ℤ) (D : ℕ) :
    (gaussianScanIntDivLive x D).peak ≤ 256 * (x.natAbs.size + D.size + 4) ^ 2 := by
  have hp := (gaussian_signed_division_live_certificate x D).2
  have hv : (gaussianSignedDivisionLive x D).previous.value.quotient.natAbs.size ≤ x.natAbs.size := by
    rw [gaussian_signed_division_live_previous, (gaussian_charged_signed_certificate _ _).1,
      (gaussian_signed_division_correct _ _).1]
    by_cases hD : D = 0
    · simp [hD]
    · exact gaussian_integer_div_bits x D _ (Nat.pos_of_ne_zero hD) (le_refl _)
  dsimp only [gaussianScanIntDivLive]
  apply max_le <;> nlinarith only [hp, hv, Nat.zero_le x.natAbs.size, Nat.zero_le D.size]

/-- G371: both copied signed results preserve the original whole scan records. -/
theorem gaussian_log_final_live_primitives (x y : ℤ) (D : ℕ) :
    ((gaussianScanIntMulLive x y).previous = gaussianScanIntMul x y ∧
      (gaussianScanIntMulLive x y).peak ≤ 128 * (x.natAbs.size + y.natAbs.size + 4) ^ 2) ∧
    ((gaussianScanIntDivLive x D).previous = gaussianScanIntDiv x D ∧
      (gaussianScanIntDivLive x D).peak ≤ 256 * (x.natAbs.size + D.size + 4) ^ 2) :=
  ⟨⟨gaussian_scan_int_mul_live_previous x y, gaussian_scan_int_mul_live_peak x y⟩,
    ⟨gaussian_scan_int_div_live_previous x D, gaussian_scan_int_div_live_peak x D⟩⟩

/-- G372: completed result slots accumulate, but operation scratch does not. -/
theorem gaussian_numeric_sequence_peak_bound (xs : List (ℕ × ℕ)) (W P : ℕ)
    (h : ∀ x ∈ xs, x.1 ≤ W ∧ x.2 ≤ P) :
    gaussianNumericSequencePeak xs ≤ xs.length * W + P := by
  induction xs with
  | nil => simp [gaussianNumericSequencePeak]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [gaussianNumericSequencePeak, List.length_cons]
    apply max_le
    · exact hx.2.trans (Nat.le_add_left _ _)
    · calc
        x.1 + gaussianNumericSequencePeak xs ≤ W + (xs.length * W + P) := Nat.add_le_add hx.1 ht
        _ = _ := by ring

private theorem numeric_sequence_last (xs : List (ℕ × ℕ)) (out : ℕ) :
    out ≤ gaussianNumericSequencePeak (xs ++ [(out, out)]) := by
  induction xs with
  | nil => simp [gaussianNumericSequencePeak]
  | cons x xs ih =>
    exact (ih.trans (Nat.le_add_left _ _)).trans (le_max_right _ _)

/-- G373: the new loop and primitive outputs supply the whole old log record. -/
theorem gaussian_integer_log_live_previous (e u b : ℕ) :
    (gaussianIntegerLogLive e u b).previous = gaussianScanIntegerLog e u b := by
  dsimp only [gaussianIntegerLogLive, gaussianScanIntegerLog]
  simp only [gaussian_log_loop_live_previous, gaussian_scan_int_mul_live_previous,
    gaussian_scan_int_div_live_previous, gaussian_scan_nat_mul_live_previous]

/-- G376: original inputs and the complete output/counter record are covered. -/
theorem gaussian_integer_log_live_resident (e u b : ℕ) :
    let r := gaussianIntegerLogLive e u b
    e.size + u.size + b.size + 3 ≤ r.peak ∧ gaussianLogResultWords r.previous.value ≤ r.peak := by
  dsimp only [gaussianIntegerLogLive]
  exact ⟨Nat.le_add_right _ _, (numeric_sequence_last _ _).trans (Nat.le_add_left _ _)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

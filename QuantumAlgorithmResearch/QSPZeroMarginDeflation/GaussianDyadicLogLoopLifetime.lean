import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLoopLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicMulLifetime
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedLogScans
set_option backward.isDefEq.respectTransparency false
/-! Whole-record erasure and separate recursive-frame / active-step bounds. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_scan_nat_mul_live_previous (x y : ℕ) :
    (gaussianScanNatMulLive x y).previous = gaussianScanNatMul x y := by
  simp only [gaussianScanNatMulLive, gaussianScanNatMul, gaussian_signed_mul_live_previous]

/-- G366: the copied magnitude belongs to the same live radix multiplication. -/
theorem gaussian_scan_nat_mul_live_certificate (x y : ℕ) :
    let r := gaussianScanNatMulLive x y
    r.previous = gaussianScanNatMul x y ∧ r.peak ≤ 512 * (x.size + y.size + 4) ^ 2 ∧
    x.size + y.size + 2 ≤ r.peak ∧ r.previous.value.size + 1 ≤ r.peak := by
  have hp := (gaussian_signed_mul_live_certificate (x : ℤ) (y : ℤ)).2
  have hm := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) x.size y.size (by simp) (by simp)
  have hv : (gaussianSignedMulLive (x : ℤ) (y : ℤ)).previous.value.natAbs.size ≤ x.size + y.size := by
    rw [gaussian_signed_mul_live_previous, (gaussian_signed_mul_certificate _ _).1]
    exact hm
  simp only [Int.natAbs_natCast] at hp
  refine ⟨gaussian_scan_nat_mul_live_previous x y, ?_, ?_, ?_⟩
  · dsimp only [gaussianScanNatMulLive]
    rw [add_max]
    apply max_le <;> nlinarith only [hp, hv, Nat.zero_le x.size, Nat.zero_le y.size]
  · dsimp only [gaussianScanNatMulLive]; omega
  · dsimp only [gaussianScanNatMulLive]; omega

/-- G367: all six state fields and the original complete loop fee are equal. -/
theorem gaussian_log_loop_live_previous (A D n : ℕ) :
    (gaussianLogLoopLive A D n).previous = gaussianScanLogLoop A D n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gaussianLogLoopLive, gaussianLogLoopLiveStep,
      gaussianScanLogLoop, ih, gaussian_scan_nat_mul_live_previous]

private theorem log_step_inputs_le (inputs state index power factorial scale denominator term scaled numerator muls adds output p1 p2 p3 p4 p5 p6 : ℕ) :
    inputs ≤ gaussianLogLoopStepPeak inputs state index power factorial scale denominator term scaled numerator muls adds output p1 p2 p3 p4 p5 p6 := by
  dsimp only [gaussianLogLoopStepPeak]
  omega

private theorem log_step_output_le (inputs state index power factorial scale denominator term scaled numerator muls adds output p1 p2 p3 p4 p5 p6 : ℕ) :
    output ≤ gaussianLogLoopStepPeak inputs state index power factorial scale denominator term scaled numerator muls adds output p1 p2 p3 p4 p5 p6 := by
  dsimp only [gaussianLogLoopStepPeak]
  omega

private theorem log_loop_live_step_resident (A D n : ℕ)
    (r : GaussianPrimitiveLiveRun (GaussianScanResult GaussianLogIntegerState)) :
    A.size + D.size + (n + 1).size + 3 ≤ (gaussianLogLoopLiveStep A D n r).peak ∧
    gaussianLogStateWords (gaussianLogLoopLiveStep A D n r).previous.value ≤ (gaussianLogLoopLiveStep A D n r).peak := by
  dsimp only [gaussianLogLoopLiveStep]
  constructor
  · refine le_trans (show A.size + D.size + (n + 1).size + 3 ≤ A.size + D.size + n.size + (n + 1).size + 6 by omega) ?_
    apply le_trans ?_ (le_max_right _ _)
    exact log_step_inputs_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · apply le_trans ?_ (le_max_right _ _)
    exact log_step_output_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- G369: neither inputs nor the returned state may disappear from the peak. -/
theorem gaussian_log_loop_live_resident (A D n : ℕ) :
    let r := gaussianLogLoopLive A D n
    A.size + D.size + n.size + 3 ≤ r.peak ∧ gaussianLogStateWords r.previous.value ≤ r.peak := by
  cases n with
  | zero => simp [gaussianLogLoopLive, gaussianLogStateWords]
  | succ n => exact log_loop_live_step_resident A D n (gaussianLogLoopLive A D n)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

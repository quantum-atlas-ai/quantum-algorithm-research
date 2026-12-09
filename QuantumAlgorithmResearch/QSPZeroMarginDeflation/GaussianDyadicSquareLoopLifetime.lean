import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSquareLoopLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpComplexLifetime
set_option backward.isDefEq.respectTransparency false
/-! Complete restoration-square records and unconditional state coverage. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G398: same actual fraction, production counters and all earlier charges. -/
theorem gaussian_square_loop_live_previous (x : GaussianIntegerFraction) (h : ℕ) :
    (gaussianSquareLoopLive x h).previous = gaussianScanSquareLoop x h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [gaussianSquareLoopLive, gaussianSquareLoopLiveStep, gaussianScanSquareLoop,
      ih, gaussian_scan_complex_mul_live_previous, gaussian_scan_nat_mul_live_previous]

theorem gaussian_square_loop_counter_values (x : GaussianIntegerFraction) (h : ℕ) :
    (gaussianIntegerSquareRun x h).multiplications = 5 * h ∧
    (gaussianIntegerSquareRun x h).additions = 2 * h := by
  induction h with
  | zero => simp [gaussianIntegerSquareRun]
  | succ h ih =>
    change (gaussianIntegerSquareRun x h).multiplications + 5 = 5 * (h + 1) ∧
      (gaussianIntegerSquareRun x h).additions + 2 = 2 * (h + 1)
    rw [ih.1, ih.2]
    constructor <;> omega

private theorem square_live_step_resident (x : GaussianIntegerFraction) (h : ℕ)
    (r : GaussianPrimitiveLiveRun (GaussianScanResult GaussianIntegerSquareResult)) :
    x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size + (h + 1).size + 4 ≤
      (gaussianSquareLoopLiveStep x h r).peak ∧
    gaussianSquareStateWords (gaussianSquareLoopLiveStep x h r).previous.value ≤
      (gaussianSquareLoopLiveStep x h r).peak := by
  dsimp only [gaussianSquareLoopLiveStep, gaussianNumericSequencePeak]
  constructor <;> omega

/-- G400: the original fraction and every returned state field are covered. -/
theorem gaussian_square_loop_live_resident (x : GaussianIntegerFraction) (h : ℕ) :
    let r := gaussianSquareLoopLive x h
    x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size + h.size + 4 ≤ r.peak ∧
    gaussianSquareStateWords r.previous.value ≤ r.peak := by
  cases h with
  | zero =>
    simp only [gaussianSquareLoopLive, gaussianSquareStateWords, gaussianSquareStateScan]
    norm_num
  | succ h => exact square_live_step_resident x h (gaussianSquareLoopLive x h)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

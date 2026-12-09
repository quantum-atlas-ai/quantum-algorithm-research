import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpComplexLifetime
set_option backward.isDefEq.respectTransparency false
/-! Whole Taylor records and unconditional numerical input/output residency. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G395: actual new products return all the old state fields and charges. -/
theorem gaussian_exp_loop_live_previous (x : GaussianDyadicScalar) (D n : ℕ) :
    (gaussianExpLoopLive x D n).previous = gaussianScanExpLoop x D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gaussianExpLoopLive, gaussianExpLoopLiveStep, gaussianScanExpLoop, ih,
      gaussian_scan_complex_mul_live_previous, gaussian_scan_int_mul_live_previous,
      gaussian_scan_nat_mul_live_previous]

theorem gaussian_exp_loop_counter_values (x : GaussianDyadicScalar) (D n : ℕ) :
    (gaussianExpIntegerRun x D n).multiplications = 8 * n ∧
    (gaussianExpIntegerRun x D n).additions = 4 * n := by
  induction n with
  | zero => simp [gaussianExpIntegerRun]
  | succ n ih =>
    change (gaussianExpIntegerRun x D n).multiplications + 8 = 8 * (n + 1) ∧
      (gaussianExpIntegerRun x D n).additions + 4 = 4 * (n + 1)
    rw [ih.1, ih.2]
    constructor <;> omega

private theorem exp_loop_live_step_resident (x : GaussianDyadicScalar) (D n : ℕ)
    (r : GaussianPrimitiveLiveRun (GaussianScanResult GaussianExpIntegerState)) :
    x.1.natAbs.size + x.2.natAbs.size + D.size + (n + 1).size + 4 ≤ (gaussianExpLoopLiveStep x D n r).peak ∧
    gaussianExpStateWords (gaussianExpLoopLiveStep x D n r).previous.value ≤ (gaussianExpLoopLiveStep x D n r).peak := by
  dsimp only [gaussianExpLoopLiveStep, gaussianNumericSequencePeak]
  constructor <;> omega

/-- G397: original inputs and the complete returned state never vanish from the model. -/
theorem gaussian_exp_loop_live_resident (x : GaussianDyadicScalar) (D n : ℕ) :
    let r := gaussianExpLoopLive x D n
    x.1.natAbs.size + x.2.natAbs.size + D.size + n.size + 4 ≤ r.peak ∧
    gaussianExpStateWords r.previous.value ≤ r.peak := by
  cases n with
  | zero =>
    simp only [gaussianExpLoopLive, gaussianExpStateWords, gaussianExpStateScan]
    norm_num
  | succ n => exact exp_loop_live_step_resident x D n (gaussianExpLoopLive x D n)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

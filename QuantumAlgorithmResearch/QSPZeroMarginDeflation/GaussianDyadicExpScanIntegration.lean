import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScanIntegrationModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedResources
set_option backward.isDefEq.respectTransparency false
/-! Same-record split execution and its selected four-loop scan certificate.
The old input-derived word audit supplies the premises; no caller-side
intermediate value or word certificate is added to the accuracy theorem. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G248: the old complete work predicate pays both executed loop scans. -/
theorem gaussian_loop_scan_integer_exp_certificate (a B b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianLoopScanIntegerExp a x B b
    r.value = gaussianCountedIntegerExp a x B b ∧
    (∀ W : ℕ, GaussianExpWorkBounded a x B b W →
      let n := gaussianExpTerms B (b + 2)
      let h := gaussianExpScale B
      r.charge ≤ 32768 * (n + h + 2) * (W + n.size + h.size + 8) ^ 2) := by
  dsimp only
  refine ⟨gaussian_loop_scan_integer_exp_value a B b x, ?_⟩
  intro W hw
  let n := gaussianExpTerms B (b + 2)
  let h := gaussianExpScale B
  let D := 2 ^ (a + h)
  let r := gaussianExpIntegerRun x D n
  obtain ⟨ht, hs, _hf⟩ := hw
  have hn : 0 < n := by dsimp [n, gaussianExpTerms]; omega
  have hh : 0 < h := by dsimp [h, gaussianExpScale]; omega
  have hz := ht 0 hn
  have hx : GaussianScalarBits x W :=
    ⟨hz x.1 (by simp [gaussianExpIntegerWork]), hz x.2 (by simp [gaussianExpIntegerWork])⟩
  have hD : D.size ≤ W := by
    simpa only [Int.natAbs_natCast] using hz (D : ℤ) (by simp [gaussianExpIntegerWork, D, h])
  have hq := hs 0 hh
  have hqr : r.numerator.1.natAbs.size ≤ W :=
    hq r.numerator.1 (by simp [gaussianIntegerSquareWork, gaussianIntegerSquareRun, r, D, n, h])
  have hqi : r.numerator.2.natAbs.size ≤ W :=
    hq r.numerator.2 (by simp [gaussianIntegerSquareWork, gaussianIntegerSquareRun, r, D, n, h])
  have hqd : r.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using hq (r.denominator : ℤ)
      (by simp [gaussianIntegerSquareWork, gaussianIntegerSquareRun, r, D, n, h])
  have htfee := gaussian_scan_exp_loop_charge x D n W hx hD ht
  have hsfee := gaussian_scan_square_loop_charge ⟨r.numerator, r.denominator⟩ h W ⟨⟨hqr, hqi⟩, hqd⟩ hs
  let U := W + n.size + h.size + 8
  have ht' : (gaussianScanExpLoop x D n).charge ≤ 32768 * (n + 1) * U ^ 2 :=
    htfee.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [U]; omega) 2))
  have hs' : (gaussianScanSquareLoop ⟨r.numerator, r.denominator⟩ h).charge ≤ 32768 * (h + 1) * U ^ 2 :=
    hsfee.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [U]; omega) 2))
  change (gaussianScanExpLoop x D n).charge +
    (gaussianScanSquareLoop ⟨(gaussianScanExpLoop x D n).value.numerator,
      (gaussianScanExpLoop x D n).value.denominator⟩ h).charge ≤ 32768 * (n + h + 2) * U ^ 2
  rw [gaussian_scan_exp_loop_value]
  change (gaussianScanExpLoop x D n).charge +
    (gaussianScanSquareLoop ⟨r.numerator, r.denominator⟩ h).charge ≤ 32768 * (n + h + 2) * U ^ 2
  nlinarith only [ht', hs']

/-- The complete split record erases exactly, for every signed input. -/
theorem gaussian_loop_scan_split_core_value (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianLoopScanSplitCore a x B b).value = gaussianOptimizedSplitCore a x B b := by
  simp only [gaussianLoopScanSplitCore, gaussian_loop_scan_integer_exp_value, gaussianOptimizedSplitCore]

/-- G249: all four loops of the actual real and phase calls are charged. -/
theorem gaussian_loop_scan_split_core_certificate (a B b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianLoopScanSplitCore a x B b
    r.value = gaussianOptimizedSplitCore a x B b ∧
    (∀ W : ℕ, GaussianSplitAllWorkBounded a x B b W →
      let T := gaussianSplitExpLoopSteps B b
      r.charge ≤ 32768 * T * (W + 2 * T.size + 8) ^ 2) := by
  dsimp only
  refine ⟨gaussian_loop_scan_split_core_value a B b x, ?_⟩
  intro W hw
  let p := gaussianSplitPrecision B b
  let y := gaussianReducedAngle a x.2 p
  obtain ⟨hr, _h5, _h239, _hpi, _hred, _hang, hq, _hfin, _hprod⟩ := hw
  have fr := (gaussian_loop_scan_integer_exp_certificate a B p (x.1, 0)).2 W hr
  have fq := (gaussian_loop_scan_integer_exp_certificate (p + 3) 8 (p + 3) (0, y)).2 W hq
  let nr := gaussianExpTerms B (p + 2)
  let sr := gaussianExpScale B
  let nq := gaussianExpTerms 8 (p + 3 + 2)
  let sq := gaussianExpScale 8
  let T := gaussianSplitExpLoopSteps B b
  have hT : T = nr + sr + nq + sq + 4 := rfl
  have hnrb : nr.size ≤ T.size := Nat.size_le_size (by omega)
  have hsrb : sr.size ≤ T.size := Nat.size_le_size (by omega)
  have hnqb : nq.size ≤ T.size := Nat.size_le_size (by omega)
  have hsqb : sq.size ≤ T.size := Nat.size_le_size (by omega)
  let U := W + 2 * T.size + 8
  change (gaussianLoopScanIntegerExp a (x.1, 0) B p).charge ≤
    32768 * (nr + sr + 2) * (W + nr.size + sr.size + 8) ^ 2 at fr
  change (gaussianLoopScanIntegerExp (p + 3) (0, y) 8 (p + 3)).charge ≤
    32768 * (nq + sq + 2) * (W + nq.size + sq.size + 8) ^ 2 at fq
  have hrfee : (gaussianLoopScanIntegerExp a (x.1, 0) B p).charge ≤
      32768 * (nr + sr + 2) * U ^ 2 :=
    fr.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [U]; omega) 2))
  have hqfee : (gaussianLoopScanIntegerExp (p + 3) (0, y) 8 (p + 3)).charge ≤
      32768 * (nq + sq + 2) * U ^ 2 :=
    fq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [U]; omega) 2))
  simp only [gaussianLoopScanSplitCore,
    (gaussian_counted_pi_correct (gaussianSplitPrecision B b + x.2.natAbs.size + 2)).1]
  change (gaussianLoopScanIntegerExp a (x.1, 0) B p).charge +
    (gaussianLoopScanIntegerExp (p + 3) (0, y) 8 (p + 3)).charge ≤ 32768 * T * U ^ 2
  calc
    _ ≤ 32768 * (nr + sr + 2) * U ^ 2 + 32768 * (nq + sq + 2) * U ^ 2 :=
      Nat.add_le_add hrfee hqfee
    _ = _ := by rw [hT]; ring

/-- G250: original real-part input bound supplies accuracy, output bits and
all four selected loop fees, with no intermediate caller-side certificate. -/
theorem gaussian_loop_scan_split_input_certificate (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : |(gaussianScalarDecode a x).re| ≤ (B : ℝ)) :
    let r := gaussianLoopScanSplitCore a x B b
    let S := gaussianSplitSize a B b x
    let T := gaussianSplitExpLoopSteps B b
    ‖gaussianScalarDecode b r.value.value - Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b ∧
    GaussianScalarBits r.value.value (b + 2 * B + 3) ∧
    r.charge ≤ 32768 * T * (65536 * S ^ 3 + 2 * T.size + 8) ^ 2 := by
  dsimp only
  have hw := gaussian_split_all_work_bits a B b x hx
  refine ⟨?_, ?_, (gaussian_loop_scan_split_core_certificate a B b x).2 _ hw⟩
  · rw [gaussian_loop_scan_split_core_value, gaussian_optimized_split_core_value]
    exact gaussian_split_exp_error a B b x hx
  · rw [gaussian_loop_scan_split_core_value, gaussian_optimized_split_core_value]
    exact gaussian_split_exp_output_bits a B b x hx

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

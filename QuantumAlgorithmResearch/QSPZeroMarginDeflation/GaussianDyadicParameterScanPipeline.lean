import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogScanPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! A narrow R29 consumer fed by one actual shared parameter plan. Numerical
FFT, source, log, split and extraction kernels are reused unchanged. The old
selector is not executed alongside this producer to supply its values. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- Four existing numerical stages with externally materialized parameter
words. These are the charged plan's actual words, not a separately calculated
reference precision record. The returned exponent is likewise plan-provided. -/
def generalFloorPreparedParameterLogControlRun (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) : GaussianLogControlStages d p.k :=
  let k := p.k
  let s := p.s
  let P := p.precisions
  let t1 := gaussianFFTDirectStorage P.first k
  let t2 := gaussianFFTDirectStorage P.log k
  let t3 := gaussianFFTDirectStorage P.half k
  let t4 := gaussianFFTDirectStorage P.last k
  let padded := Vector.ofFn (fun j : Fin (2 ^ k) => if h : j.val < d + 1 then source[j.val] else (0, 0))
  let first := gaussianFFTControlPositive (2 ^ P.first) k t1 padded
  let setup := gaussianBinaryDefectSetup P.first s
  let defects := first.binary.run.values.map (gaussianBinaryDefectCore setup.scale setup.dc)
  let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
  let us := inputs.map (fun z => z.value)
  let logs := gaussianScanLogArray (2 * P.first + s) P.log us
  let logValues := logs.values
  let inputCharge := (2 ^ k).size + 8 + (∑ j : Fin (2 ^ k),
    (inputs[j.val].charge + 8 * (j.val.size + defects[j.val].value.natAbs.size + us[j.val].size + 8)))
  let second := gaussianFFTControl (2 ^ P.log) k t2 logValues
  let bins := gaussianBinaryHalfBins k second.binary.run.values
  let third := gaussianFFTControlPositive (2 ^ P.half) k t3 bins.values
  let samples := third.binary.run.values.map (fun z => gaussianOptimizedSplitCore P.half z (s + 2) P.last)
  let sampleValues := samples.map (fun r => r.value)
  let fourth := gaussianFFTControl (2 ^ P.last) k t4 sampleValues
  let output : GaussianDyadicInput d :=
    ⟨p.exponent, fun i => (fourth.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.binary.run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  let prepare := P.first + P.log + P.half + P.last + 4 +
    (∑ j : Fin (2 ^ k), (gaussianFFTMoveCharge k padded[j.val] +
      gaussianFFTMoveCharge k logValues[j.val] + gaussianFFTMoveCharge k sampleValues[j.val]))
  ⟨⟨first, second, third, fourth, output,
    setup.charge + (∑ j : Fin (2 ^ k), defects[j.val].charge) + bins.charge, prepare⟩,
    inputCharge + logs.charge⟩

structure GaussianParameterControlFiniteRun (d : ℕ) where
  previous : GaussianLogControlFiniteRun d
  parameterCharge : ℕ

/-- One plan's values control source conversion, all four existing stages and
output decoding; its own charge is retained in the same public record. -/
def generalFloorParameterScanFiniteRun (d t : ℕ) (input : GaussianDyadicArray d) :
    GaussianParameterControlFiniteRun d :=
  let plan := gaussianParameterScan d t
  let p := plan.value
  let source := gaussianBinarySourceArray d p.first input
  let r := generalFloorPreparedParameterLogControlRun d p source.values
  let erased := gaussianFFTControlErase r.stages
  let out := gaussianBinaryExtract d p.k p.exponent r.stages.fourth.binary.run.values
  ⟨⟨⟨⟨out.output, source.charge, erased.kernel.fftCharge, r.stages.pointCharge, out.charge⟩,
      gaussianFFTControlStageCharge r.stages⟩, r.logCharge⟩, plan.charge⟩

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Complete-stage erasure, including output exponent and every old fee.
The reference parameter record appears only in this mathematical comparison. -/
theorem gaussian_prepared_parameter_log_reference (d t : ℕ)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    generalFloorPreparedParameterLogControlRun d (gaussianParameterReference d t) source =
      generalFloorPreparedLogControlRun d k s v source := by
  rfl

/-- No old producer executes alongside: its full public record is recovered
by value erasure of the one paid plan and one actual numerical execution. -/
theorem gaussian_parameter_control_finite_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterScanFiniteRun d t input).previous =
      generalFloorLogControlFiniteRun d t input := by
  dsimp only [generalFloorParameterScanFiniteRun]
  rw [gaussian_parameter_scan_value]
  rfl

theorem gaussian_parameter_control_finite_parameter_charge (d t : ℕ)
    (input : GaussianDyadicArray d) :
    (generalFloorParameterScanFiniteRun d t input).parameterCharge =
      (gaussianParameterScan d t).charge := by
  rfl

/-- G244: whole original R29 record, same output and full-circle guarantees,
plus the declared fee of this actual shared parameter execution. -/
theorem gaussian_parameter_control_finite_certificate (d t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorParameterScanFiniteRun d t input
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.previous.previous.previous.output))
    r.previous = generalFloorLogControlFiniteRun d t input ∧
    r.parameterCharge = (gaussianParameterScan d t).charge ∧
    r.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    r.previous.previous.previous.sourceCharge + r.previous.previous.previous.fftCharge +
      r.previous.previous.previous.pointCharge + r.previous.previous.previous.outputCharge +
      r.previous.previous.controlCharge + r.previous.logCharge + r.parameterCharge ≤
        2 ^ 96 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 5) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let m := (d + 1).size
  let S := t + m + 16
  let A := k + s + v + 16
  let B := (gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 5
  let r := generalFloorParameterScanFiniteRun d t input
  have heq := gaussian_parameter_control_finite_previous d t input
  have h := gaussian_log_control_finite_certificate d t input hd hP
  rw [← heq] at h
  have hcharge := gaussian_parameter_control_finite_parameter_charge d t input
  dsimp only
  refine ⟨heq, hcharge, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have hm : m ≤ A := by dsimp only [A, v, s, m]; omega
  have hS : S ≤ A := by dsimp only [S, A, v, s, m]; omega
  have hbits : S.size ≤ A :=
    (by exact Nat.size_le.mpr Nat.lt_two_pow_self : S.size ≤ S).trans hS
  have hp := gaussian_parameter_scan_charge d t
  change (gaussianParameterScan d t).charge ≤ 4096 + 8 * m + 512 * S.size at hp
  have hparam : r.parameterCharge ≤ 1024 * A := by
    rw [gaussian_parameter_control_finite_parameter_charge]
    omega
  have hA5 : A ≤ A ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ A) (by decide : 1 ≤ 5)
  have hAN : A ≤ 2 ^ k * A ^ 5 := hA5.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hparamB : r.parameterCharge ≤ 1024 * B := by
    apply hparam.trans
    apply Nat.mul_le_mul_left 1024
    exact hAN.trans (by dsimp only [B]; omega)
  have hold := h.2.2.2.2
  change r.previous.previous.previous.sourceCharge + r.previous.previous.previous.fftCharge +
    r.previous.previous.previous.pointCharge + r.previous.previous.previous.outputCharge +
    r.previous.previous.controlCharge + r.previous.logCharge ≤ 19807040628566084398385987584 * B at hold
  change _ ≤ 2 ^ 96 * B
  calc
    _ ≤ 19807040628566084398385987584 * B + 1024 * B := Nat.add_le_add hold hparamB
    _ = (19807040628566084398385987584 + 1024) * B := by ring
    _ ≤ 2 ^ 96 * B := Nat.mul_le_mul_right B (by norm_num)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

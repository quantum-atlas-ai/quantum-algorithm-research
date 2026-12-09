import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableScanPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitControlPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! All four FFTs consume the newly materialized paid tables. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- G299: table replacement preserves the entire earlier stage record. -/
theorem gaussian_prepared_table_scan_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedTableScanRun d p source).previous = generalFloorPreparedControlledSplitRun d p source := by
  dsimp only [generalFloorPreparedTableScanRun, generalFloorPreparedControlledSplitRun]
  simp only [gaussian_scan_fft_storage_previous]

theorem gaussian_parameter_table_scan_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterTableScanRun d t input).previous = generalFloorParameterControlledSplitRun d t input := by
  dsimp only [generalFloorParameterTableScanRun, generalFloorParameterControlledSplitRun]
  rw [gaussian_prepared_table_scan_previous]

/-- G300: table cost depends on the actual parameter plan, not P validity. -/
theorem gaussian_parameter_table_scan_charge (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorParameterTableScanRun d t input).tableCharge ≤ (2 : ℕ) ^ 90 * 2 ^ k * (k + s + v + 16) ^ 5 := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  have he := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at he
  have one (b : ℕ) (hb : b ≤ 32 * A) :
      (gaussianScanFFTStorage b k).tableCharge ≤ (2 : ℕ) ^ 87 * 2 ^ k * A ^ 5 := by
    have harg : b + k + 88 ≤ 128 * A := by dsimp only [A] at hb ⊢; omega
    calc
      _ ≤ (2 : ℕ) ^ 52 * 2 ^ k * (b + k + 88) ^ 5 := (gaussian_scan_fft_storage_certificate b k).2
      _ ≤ (2 : ℕ) ^ 52 * 2 ^ k * (128 * A) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg 5)
      _ = _ := by ring
  have h1 := one P.first he.1
  have h2 := one P.log he.2.1
  have h3 := one P.half he.2.2.1
  have h4 := one P.last he.2.2.2
  dsimp only [generalFloorParameterTableScanRun]
  rw [gaussian_parameter_scan_value]
  change (gaussianScanFFTStorage P.first k).tableCharge + (gaussianScanFFTStorage P.log k).tableCharge +
    (gaussianScanFFTStorage P.half k).tableCharge + (gaussianScanFFTStorage P.last k).tableCharge ≤
    (2 : ℕ) ^ 90 * 2 ^ k * A ^ 5
  norm_num at h1 h2 h3 h4 ⊢
  nlinarith only [h1, h2, h3, h4, Nat.zero_le (2 ^ k * A ^ 5)]


/-- G301: same all-circle finite output, now with all four paid tables. -/
theorem gaussian_parameter_table_scan_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterTableScanRun d t input
  let old := r.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterControlledSplitRun d t input ∧
  r.previous.previous = generalFloorParameterAssemblyFiniteRun d t input ∧
  r.previous.previous.previous = generalFloorParameterReductionFiniteRun d t input ∧
  r.previous.previous.previous.previous = generalFloorParameterPiFiniteRun d t input ∧
  r.previous.previous.previous.previous.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + r.previous.previous.previous.previous.piCharge + r.previous.previous.previous.reductionCharge + r.previous.previous.assemblyCharge + r.previous.setupCharge + r.tableCharge ≤
      (2 : ℕ) ^ 114 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7)
 := by
  intro d t input hd hP
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let B := (gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 7
  let r := generalFloorParameterTableScanRun d t input
  have heq := gaussian_parameter_table_scan_previous d t input
  have h := gaussian_parameter_controlled_split_certificate d t input hd hP
  rw [← heq] at h
  rcases h with ⟨hcontrol, hasm, hred, hprev, hparam, hplan, hout, hdeg, hcircle, hfee⟩
  dsimp only
  refine ⟨heq, hcontrol, hasm, hred, hprev, hparam, hplan, hout, hdeg, hcircle, ?_⟩
  have hp := gaussian_parameter_table_scan_charge d t input
  change r.tableCharge ≤ (2 : ℕ) ^ 90 * 2 ^ k * A ^ 5 at hp
  have hA : 1 ≤ A := by dsimp only [A]; omega
  have h57 : A ^ 5 ≤ A ^ 7 := pow_le_pow_right₀ hA (by decide)
  have hNB : 2 ^ k * A ^ 5 ≤ B :=
    (Nat.mul_le_mul_left (2 ^ k) h57).trans (Nat.le_add_left _ _)
  have hpB : r.tableCharge ≤ (2 : ℕ) ^ 90 * B := by
    calc
      _ ≤ (2 : ℕ) ^ 90 * 2 ^ k * A ^ 5 := hp
      _ = (2 : ℕ) ^ 90 * (2 ^ k * A ^ 5) := by ring
      _ ≤ (2 : ℕ) ^ 90 * B := Nat.mul_le_mul_left _ hNB
  change _ ≤ (2 : ℕ) ^ 113 * B at hfee
  change _ ≤ (2 : ℕ) ^ 114 * B
  calc
    _ ≤ (2 : ℕ) ^ 113 * B + (2 : ℕ) ^ 90 * B := Nat.add_le_add hfee hpB
    _ = ((2 : ℕ) ^ 113 + (2 : ℕ) ^ 90) * B := by ring
    _ ≤ (2 : ℕ) ^ 114 * B := Nat.mul_le_mul_right B (by norm_num)



end QuantumAlgorithmResearch.QSPZeroMarginDeflation

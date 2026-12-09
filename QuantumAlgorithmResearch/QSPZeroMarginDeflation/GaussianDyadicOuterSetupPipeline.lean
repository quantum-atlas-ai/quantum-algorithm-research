import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOuterSetupPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOuterSetupScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableScanPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Complete R44 erasure and original-input certificate for one paid outer setup.
Earlier initial power allowances remain part of the conserved public record. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- All seven actual words drive the old numerical path; only the shape proof
is erased by the vector cast. No old producer is run to recover a field. -/
theorem gaussian_prepared_outer_setup_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedOuterSetupRun d p source).previous = generalFloorPreparedTableScanRun d p source := by
  have pad (w : GaussianOuterSetupValues p.k) :
      (Vector.ofFn (fun j : Fin w.count => if h : j.val < d + 1 then source[j.val] else (0, 0))).cast w.count_eq =
        (Vector.ofFn (fun j : Fin (2 ^ p.k) => if h : j.val < d + 1 then source[j.val] else (0, 0))) := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_cast, Vector.getElem_ofFn]
  dsimp only [generalFloorPreparedOuterSetupRun]
  rw [pad]
  simp only [gaussian_outer_setup_scan_value, gaussianOuterSetupReference]
  rfl

theorem gaussian_parameter_outer_setup_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterOuterSetupRun d t input).previous = generalFloorParameterTableScanRun d t input := by
  dsimp only [generalFloorParameterOuterSetupRun, generalFloorParameterTableScanRun]
  rw [gaussian_prepared_outer_setup_previous]

/-- G304: whole prepared and public finite records, without input validity. -/
theorem gaussian_outer_setup_previous_certificate :
    (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
      (generalFloorPreparedOuterSetupRun d p source).previous = generalFloorPreparedTableScanRun d p source) ∧
    (∀ (d t : ℕ) (input : GaussianDyadicArray d),
      (generalFloorParameterOuterSetupRun d t input).previous = generalFloorParameterTableScanRun d t input) :=
  ⟨gaussian_prepared_outer_setup_previous, gaussian_parameter_outer_setup_previous⟩

theorem gaussian_parameter_outer_setup_charge_eq (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterOuterSetupRun d t input).setupCharge =
      (gaussianOuterSetupScan (gaussianParameterScan d t).value).charge := by
  rfl

/-- Actual parameter words, including exponentially-valued denominators,
need only their already proved linear encoded precision envelope. -/
theorem gaussian_parameter_outer_setup_charge (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorParameterOuterSetupRun d t input).setupCharge ≤
      (2 : ℕ) ^ 20 * (k + s + v + 16) := by
  rw [gaussian_parameter_outer_setup_charge_eq, gaussian_parameter_scan_value]
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  have hp := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at hp
  have h := gaussian_outer_setup_scan_charge (gaussianParameterReference d t)
  change (gaussianOuterSetupScan (gaussianParameterReference d t)).charge ≤
    4096 * (k + s + P.first + P.log + P.half + P.last + 16) at h
  change _ ≤ (2 : ℕ) ^ 20 * A
  apply h.trans
  norm_num
  dsimp only [A] at hp ⊢
  omega

/-- G305: same original all-circle result, all older records and fees, and
this additional conservative setup scope from the same real parameter plan. -/
theorem gaussian_parameter_outer_setup_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterOuterSetupRun d t input
  let prev := r.previous
  let old := prev.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterTableScanRun d t input ∧
  r.setupCharge = (gaussianOuterSetupScan (gaussianParameterScan d t).value).charge ∧
  prev.previous = generalFloorParameterControlledSplitRun d t input ∧
  prev.previous.previous = generalFloorParameterAssemblyFiniteRun d t input ∧
  prev.previous.previous.previous = generalFloorParameterReductionFiniteRun d t input ∧
  prev.previous.previous.previous.previous = generalFloorParameterPiFiniteRun d t input ∧
  prev.previous.previous.previous.previous.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + prev.previous.previous.previous.previous.piCharge +
    prev.previous.previous.previous.reductionCharge + prev.previous.previous.assemblyCharge + prev.previous.setupCharge + prev.tableCharge +
    r.setupCharge ≤ (2 : ℕ) ^ 115 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) := by
  intro d t input hd hP
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let B := (gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 7
  let r := generalFloorParameterOuterSetupRun d t input
  have heq := gaussian_parameter_outer_setup_previous d t input
  have h := gaussian_parameter_table_scan_certificate d t input hd hP
  rw [← heq] at h
  rcases h with ⟨hcontrol, hasm, hred, hpi, hexp, herase, hplan, hout, hdeg, hcircle, hfee⟩
  dsimp only
  refine ⟨heq, gaussian_parameter_outer_setup_charge_eq d t input,
    hcontrol, hasm, hred, hpi, hexp, herase, hplan, hout, hdeg, hcircle, ?_⟩
  have hp := gaussian_parameter_outer_setup_charge d t input
  change r.setupCharge ≤ (2 : ℕ) ^ 20 * A at hp
  have hA : 1 ≤ A := by dsimp only [A]; omega
  have hA7 : A ≤ A ^ 7 := by
    simpa only [pow_one] using pow_le_pow_right₀ hA (by decide : 1 ≤ 7)
  have hAB : A ≤ B := by
    calc
      A ≤ A ^ 7 := hA7
      _ ≤ 2 ^ k * A ^ 7 := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ B := Nat.le_add_left _ _
  have hpB : r.setupCharge ≤ (2 : ℕ) ^ 20 * B := hp.trans (Nat.mul_le_mul_left _ hAB)
  change _ ≤ (2 : ℕ) ^ 114 * B at hfee
  change _ ≤ (2 : ℕ) ^ 115 * B
  calc
    _ ≤ (2 : ℕ) ^ 114 * B + (2 : ℕ) ^ 20 * B := Nat.add_le_add hfee hpB
    _ = ((2 : ℕ) ^ 114 + (2 : ℕ) ^ 20) * B := by ring
    _ ≤ (2 : ℕ) ^ 115 * B := Nat.mul_le_mul_right B (by norm_num)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

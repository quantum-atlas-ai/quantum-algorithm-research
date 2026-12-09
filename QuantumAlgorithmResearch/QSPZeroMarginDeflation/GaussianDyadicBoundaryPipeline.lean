import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBoundaryPipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBoundaryScans
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! The paid boundary operations feed the same four-FFT execution.
All older fee fields are preserved; these are additional control scans. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- G309: the actual paid padding preserves the entire prepared record. -/
theorem gaussian_prepared_boundary_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedBoundaryRun d p source).previous = generalFloorPreparedTableScanRun d p source := by
  dsimp only [generalFloorPreparedBoundaryRun, generalFloorPreparedTableScanRun]
  rw [gaussian_boundary_pad_values]

theorem gaussian_parameter_boundary_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterBoundaryRun d t input).previous = generalFloorParameterTableScanRun d t input := by
  dsimp only [generalFloorParameterBoundaryRun, generalFloorParameterTableScanRun]
  rw [(gaussian_boundary_seal_certificate _ _).1, gaussian_prepared_boundary_previous]

/-- G310: boundary control needs no validity or intermediate word premise. -/
theorem gaussian_parameter_boundary_charge (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorParameterBoundaryRun d t input).boundaryCharge ≤ (2 : ℕ) ^ 16 * 2 ^ k * (k + s + v + 16) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let N := 2 ^ k
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have hN : 1 ≤ N := Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ) < 2) k)
  have hk : k ≤ A := by dsimp only [A]; omega
  have hfit : d + 1 ≤ N := by
    by_cases hd : d = 0
    · simpa only [hd, Nat.zero_add] using hN
    · have h := (gaussian_sqrt_grid_sufficient d s (by omega) (by dsimp only [s]; omega)).2.1
      change 2 * d < N at h
      omega
  have hds : (d + 1).size ≤ k + 1 := by
    simpa only [N, Nat.size_pow] using Nat.size_le_size hfit
  have hNs : N.size = k + 1 := by simp only [N, Nat.size_pow]
  have harg : (d + 1).size + N.size + 8 ≤ 4 * A := by omega
  have hNN : N + 1 ≤ 2 * N := by omega
  have hp := (gaussian_boundary_pad_certificate d N (gaussianBinarySourceArray d P.first input).values).2
  have hpad : (gaussianBoundaryPad d N (gaussianBinarySourceArray d P.first input).values).charge ≤ 1024 * N * A := by
    calc
      _ ≤ 128 * (N + 1) * ((d + 1).size + N.size + 8) := hp
      _ ≤ 128 * (2 * N) * (4 * A) := by gcongr
      _ = _ := by ring
  have he := gaussian_optimized_precision_envelope k s v
  change P.first ≤ 32 * A ∧ P.log ≤ 32 * A ∧ P.half ≤ 32 * A ∧ P.last ≤ 32 * A at he
  have hE : (P.last + k).size ≤ 33 * A :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hs := (gaussian_boundary_seal_certificate d (⟨P.last + k, input.coefficients⟩ : GaussianDyadicArray d)).2
  change (gaussianScanNatAdd d 1).charge + 8 * ((P.last + k).size + (d + 1).size + 8) ≤
    64 * ((P.last + k).size + (d + 1).size + 8) at hs
  have hAN : A ≤ N * A := Nat.le_mul_of_pos_left _ (by omega)
  have hseal : (gaussianScanNatAdd d 1).charge + 8 * ((P.last + k).size + (d + 1).size + 8) ≤ 4096 * N * A := by
    calc
      _ ≤ 64 * ((P.last + k).size + (d + 1).size + 8) := hs
      _ ≤ 4096 * A := by omega
      _ ≤ 4096 * N * A := by nlinarith only [hAN]
  dsimp only [generalFloorParameterBoundaryRun]
  rw [gaussian_parameter_scan_value]
  change (gaussianBoundaryPad d N (gaussianBinarySourceArray d P.first input).values).charge +
    ((gaussianScanNatAdd d 1).charge + 8 * ((P.last + k).size + (d + 1).size + 8)) ≤
    (2 : ℕ) ^ 16 * N * A
  norm_num
  nlinarith only [hpad, hseal, Nat.zero_le (N * A)]


/-- G311: same full-circle output and all prior fees, with paid boundary controls. -/
theorem gaussian_parameter_boundary_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterBoundaryRun d t input
  let old := r.previous.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterTableScanRun d t input ∧
  r.previous.previous = generalFloorParameterControlledSplitRun d t input ∧
  r.previous.previous.previous = generalFloorParameterAssemblyFiniteRun d t input ∧
  r.previous.previous.previous.previous = generalFloorParameterReductionFiniteRun d t input ∧
  r.previous.previous.previous.previous.previous = generalFloorParameterPiFiniteRun d t input ∧
  r.previous.previous.previous.previous.previous.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + r.previous.previous.previous.previous.previous.piCharge + r.previous.previous.previous.previous.reductionCharge + r.previous.previous.previous.assemblyCharge + r.previous.previous.setupCharge + r.previous.tableCharge + r.boundaryCharge ≤
      (2 : ℕ) ^ 115 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) := by
  intro d t input hd hP
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let B := (gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 7
  let r := generalFloorParameterBoundaryRun d t input
  have heq := gaussian_parameter_boundary_previous d t input
  have h := gaussian_parameter_table_scan_certificate d t input hd hP
  rw [← heq] at h
  rcases h with ⟨hcontrol, hasm, hred, hprev, hexp, hparam, hplan, hout, hdeg, hcircle, hfee⟩
  dsimp only
  refine ⟨heq, hcontrol, hasm, hred, hprev, hexp, hparam, hplan, hout, hdeg, hcircle, ?_⟩
  have hp := gaussian_parameter_boundary_charge d t input
  change r.boundaryCharge ≤ (2 : ℕ) ^ 16 * 2 ^ k * A at hp
  have hA : 1 ≤ A := by dsimp only [A]; omega
  have h17 : A ≤ A ^ 7 := by
    simpa only [pow_one] using pow_le_pow_right₀ hA (by decide : 1 ≤ 7)
  have hNB : 2 ^ k * A ≤ B :=
    (Nat.mul_le_mul_left (2 ^ k) h17).trans (Nat.le_add_left _ _)
  have hpB : r.boundaryCharge ≤ (2 : ℕ) ^ 16 * B := by
    calc
      _ ≤ (2 : ℕ) ^ 16 * 2 ^ k * A := hp
      _ = (2 : ℕ) ^ 16 * (2 ^ k * A) := by ring
      _ ≤ (2 : ℕ) ^ 16 * B := Nat.mul_le_mul_left _ hNB
  change _ ≤ (2 : ℕ) ^ 114 * B at hfee
  change _ ≤ (2 : ℕ) ^ 115 * B
  calc
    _ ≤ (2 : ℕ) ^ 114 * B + (2 : ℕ) ^ 16 * B := Nat.add_le_add hfee hpB
    _ = ((2 : ℕ) ^ 114 + (2 : ℕ) ^ 16) * B := by ring
    _ ≤ (2 : ℕ) ^ 115 * B := Nat.mul_le_mul_right B (by norm_num)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTContext
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Original-input bound on numeric residency during FFT execution windows,
including the enclosing arrays and shared tables from that same execution. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- G327: raw input is retained once; source storage uses its total payload. -/
theorem gaussian_parameter_fft_context_peak (d t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorParameterFFTContextRun d t input).fftContextPeak ≤
      2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let N := 2 ^ k
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let p := gaussianParameterReference d t
  let src := gaussianBinarySourceArray d p.first input
  let r := generalFloorPreparedFFTContextRun d p src.values
  have hfit : d + 1 ≤ N := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp only [s]; omega)).2.1
    change 2 * d < N at h
    omega
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hNA : A ≤ N * A := Nat.le_mul_of_pos_left _ (by omega)
  have hs : (d + 1).size ≤ k + 1 := by
    simpa only [N, Nat.size_pow] using Nat.size_le_size hfit
  have hheader : (d + 1).size + 1 ≤ A := by dsimp only [A]; omega
  have henv := gaussian_optimized_precision_envelope k s v
  have hb : p.first ≤ 32 * A := henv.1
  have hcount : 2 * (d + 1) * p.first ≤ 64 * N * A := by
    calc
      _ ≤ 2 * N * (32 * A) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hfit) hb
      _ = _ := by ring
  have hsrc0 := gaussian_fft_context_source_bound d p.first input
  have hsrc : gaussianVectorFootprint src.values ≤ L + 128 * N * A := by
    change gaussianVectorFootprint src.values ≤ L + 2 * (d + 1) * p.first + (d + 1).size + 1 at hsrc0
    nlinarith only [hsrc0, hcount, hheader, hNA, Nat.zero_le (N * A)]
  have hraw : input.precision.size + gaussianVectorFootprint input.coefficients ≤ L + N * A := by
    have heq : input.precision.size + gaussianVectorFootprint input.coefficients = L + (d + 1).size + 1 := by
      dsimp only [gaussianVectorFootprint, L, gaussianArrayPayload]
      omega
    rw [heq]
    omega
  have ht := gaussian_four_stored_table_footprint_bound d t
  rw [gaussian_parameter_scan_value] at ht
  change gaussianFourStoredTableFootprint p ≤ 512 * N * A at ht
  have hm := gaussian_parameter_fft_lifetime_peak d t input hd hP
  dsimp only [generalFloorParameterFFTLifetimeRun] at hm
  rw [gaussian_parameter_scan_value] at hm
  change (generalFloorPreparedFFTLifetimeRun d p src.values).fftVectorPeak ≤ 32768 * N * A at hm
  rw [← gaussian_prepared_fft_context_previous] at hm
  change r.previous.fftVectorPeak ≤ 32768 * N * A at hm
  have harg : 2 * p.first + p.s + 8 ≤ 66 * A := by
    change 2 * p.first + s + 8 ≤ 66 * A
    dsimp only [A] at hb ⊢
    omega
  have hextra : 3 * 2 ^ p.k * (2 * p.first + p.s + 8) ≤ 256 * N * A := by
    calc
      _ ≤ 3 * N * (66 * A) := Nat.mul_le_mul_left _ harg
      _ ≤ 256 * N * A := by nlinarith only [Nat.zero_le (N * A)]
  have hr := (gaussian_prepared_fft_context_envelope d p src.values).2
  change r.fftContextPeak ≤ gaussianFourStoredTableFootprint p + gaussianVectorFootprint src.values +
    20 * r.previous.fftVectorPeak + 3 * 2 ^ p.k * (2 * p.first + p.s + 8) at hr
  dsimp only [generalFloorParameterFFTContextRun]
  rw [gaussian_parameter_scan_value]
  change input.precision.size + gaussianVectorFootprint input.coefficients + r.fftContextPeak ≤
    2 * L + (2 : ℕ) ^ 20 * N * A
  norm_num
  nlinarith only [hr, hraw, hsrc, ht, hm, hextra, Nat.zero_le (N * A)]


/-- G328: enclosing residency and the unchanged same-output certificate. -/
theorem gaussian_parameter_fft_context_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let ctx := generalFloorParameterFFTContextRun d t input
  let live := ctx.previous
  let r := live.previous
  let old := r.previous.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  ctx.previous = generalFloorParameterFFTLifetimeRun d t input ∧
  ctx.fftContextPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) ∧
  live.previous = generalFloorParameterBoundaryRun d t input ∧
  live.fftVectorPeak ≤ 32768 * 2 ^ k * (k + s + v + 16) ∧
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
  have heq := gaussian_parameter_fft_context_previous d t input
  have h := gaussian_parameter_fft_lifetime_certificate d t input hd hP
  rw [← heq] at h
  exact ⟨heq, gaussian_parameter_fft_context_peak d t input hd hP, h⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

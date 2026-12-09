import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeFFTWindow
set_option backward.isDefEq.respectTransparency false
/-! The actual paid source and enclosing buffers are controlled by the additive
encoded payload. No sample-wise multiplication of the original input payload. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

private theorem context_of_components (d k s v : ℕ) (p : GaussianParameterValues)
    (input : GaussianDyadicArray d) (hpk : p.k = k) (hps : p.s = s)
    (hfit : d + 1 ≤ 2 ^ k) (hb : p.first ≤ 32 * (k + s + v + 16))
    (ht : gaussianFourStoredTableFootprint p ≤ 512 * 2 ^ k * (k + s + v + 16))
    (hm : (generalFloorPreparedFFTContextRun d p (gaussianBinarySourceArray d p.first input).values).previous.fftVectorPeak ≤
      32768 * 2 ^ k * (k + s + v + 16)) :
    input.precision.size + gaussianVectorFootprint input.coefficients +
      (generalFloorPreparedFFTContextRun d p (gaussianBinarySourceArray d p.first input).values).fftContextPeak ≤
      2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) := by
  let N := 2 ^ k
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let src := gaussianBinarySourceArray d p.first input
  let r := generalFloorPreparedFFTContextRun d p src.values
  change gaussianFourStoredTableFootprint p ≤ 512 * N * A at ht
  change r.previous.fftVectorPeak ≤ 32768 * N * A at hm
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hNA : A ≤ N * A := Nat.le_mul_of_pos_left _ (by omega)
  have hs : (d + 1).size ≤ k + 1 := by
    simpa only [N, Nat.size_pow] using Nat.size_le_size hfit
  have hheader : (d + 1).size + 1 ≤ A := by dsimp only [A]; omega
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
  have harg : 2 * p.first + p.s + 8 ≤ 66 * A := by
    rw [hps]
    dsimp only [A] at hb ⊢
    omega
  have hextra : 3 * 2 ^ p.k * (2 * p.first + p.s + 8) ≤ 256 * N * A := by
    rw [hpk]
    calc
      _ ≤ 3 * N * (66 * A) := Nat.mul_le_mul_left _ harg
      _ ≤ 256 * N * A := by nlinarith only [Nat.zero_le (N * A)]
  have hr := (gaussian_prepared_fft_context_envelope d p src.values).2
  change r.fftContextPeak ≤ gaussianFourStoredTableFootprint p + gaussianVectorFootprint src.values +
    20 * r.previous.fftVectorPeak + 3 * 2 ^ p.k * (2 * p.first + p.s + 8) at hr
  change input.precision.size + gaussianVectorFootprint input.coefficients + r.fftContextPeak ≤
    2 * L + (2 : ℕ) ^ 20 * N * A
  norm_num
  nlinarith only [hr, hraw, hsrc, ht, hm, hextra, Nat.zero_le (N * A)]

private theorem reference_tables_bound (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gramCauchyDegreeGrid d s
    let v := s + (d + 1).size + 2
    gaussianFourStoredTableFootprint (gramCauchyDegreePlanValues d t) ≤ 512 * 2 ^ k * (k + s + v + 16) := by
  have h := gram_cauchy_degree_fft_table_footprint d t input
  change gaussianFourStoredTableFootprint (gramCauchyDegreePlan d t).value ≤ _ at h
  rw [(gram_cauchy_degree_plan_values d t).2.1] at h
  exact h

private theorem reference_vectors_bound (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gramCauchyDegreeGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorPreparedFFTContextRun d (gramCauchyDegreePlanValues d t)
      (gaussianBinarySourceArray d (gramCauchyDegreePlanValues d t).first input).values).previous.fftVectorPeak ≤
        32768 * 2 ^ k * (k + s + v + 16) := by
  have h := gram_cauchy_degree_fft_vector_peak d t input hd hP
  change (generalFloorPreparedSetupLiveRun d (gramCauchyDegreePlan d t).value
    (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values).previous.previous.previous.fftVectorPeak ≤ _ at h
  rw [gaussian_prepared_setup_live_previous, gaussian_prepared_fft_primitive_previous,
    (gram_cauchy_degree_plan_values d t).2.1] at h
  exact h

private theorem reference_context_bound (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gramCauchyDegreeGrid d s
    let v := s + (d + 1).size + 2
    input.precision.size + gaussianVectorFootprint input.coefficients +
      (generalFloorPreparedFFTContextRun d (gramCauchyDegreePlanValues d t)
        (gaussianBinarySourceArray d (gramCauchyDegreePlanValues d t).first input).values).fftContextPeak ≤
      2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) := by
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gram_cauchy_degree_grid_size d s).2.1
    change 2 * d < 2 ^ k at h
    omega
  exact context_of_components d k s v (gramCauchyDegreePlanValues d t) input rfl rfl hfit
    (gaussian_optimized_precision_envelope k s v).1
    (reference_tables_bound d t input) (reference_vectors_bound d t input hd hP)

private theorem actual_context_bound (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gramCauchyDegreeGrid d s
    let v := s + (d + 1).size + 2
    input.precision.size + gaussianVectorFootprint input.coefficients +
      (generalFloorPreparedSetupLiveRun d (gramCauchyDegreePlan d t).value
        (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values).previous.previous.fftContextPeak ≤
      2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) := by
  rw [gaussian_prepared_setup_live_previous, gaussian_prepared_fft_primitive_previous,
    (gram_cauchy_degree_plan_values d t).2.1]
  exact reference_context_bound d t input hd hP

/-- R76/G444: full frozen input/table/buffer context observer. -/
theorem gram_cauchy_degree_fft_context_resident :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := gramCauchyDegreeFFTWindowRun d t input
  w.contextResident ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) := by
  intro d t input hd hP
  exact actual_context_bound d t input hd hP

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

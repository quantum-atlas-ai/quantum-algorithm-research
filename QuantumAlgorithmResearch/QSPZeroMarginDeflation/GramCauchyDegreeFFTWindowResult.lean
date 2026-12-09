import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeFFTWindowContext
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Conservative FFT-window envelopes belong to the same retained actual run
as the original-input output and selected fee. They are not global peaks. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

private theorem prepared_fft_word_decompose (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedSetupLiveRun d p source).previous.fftWordPeak =
      (generalFloorPreparedSetupLiveRun d p source).previous.previous.fftContextPeak +
      (generalFloorPreparedSetupLiveRun d p source).previous.primitivePeak := rfl

/-- R76/G446: complete frozen same-run scoped-window contract. -/
theorem gram_cauchy_degree_fft_window_certificate :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let w := gramCauchyDegreeFFTWindowRun d t input
  let raw := w.previous.2.2
  let a := raw.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages.output
  w.previous = gramCauchyDegreePreparedRun d t input ∧
  w.windowResident = w.contextResident + raw.previous.primitivePeak + raw.setupWords ∧
  w.windowResident ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * A +
    (2 : ℕ) ^ 32 * A ^ 2 + 1024 * A ∧
  (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
      (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
      (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
      circleCompletion (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
        (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) := by
  intro d t input hd hP
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let w := gramCauchyDegreeFFTWindowRun d t input
  let raw := w.previous.2.2
  have hs : raw.fftSetupWordPeak = raw.previous.fftWordPeak + raw.setupWords :=
    (gram_cauchy_degree_prepared_records d t input).2.2.2.2.2
  have hp : raw.previous.fftWordPeak = raw.previous.previous.fftContextPeak + raw.previous.primitivePeak :=
    prepared_fft_word_decompose d _ _
  have hdecomp : w.windowResident = w.contextResident + raw.previous.primitivePeak + raw.setupWords := by
    change (input.precision.size + gaussianVectorFootprint input.coefficients) + raw.fftSetupWordPeak =
      ((input.precision.size + gaussianVectorFootprint input.coefficients) + raw.previous.previous.fftContextPeak) +
        raw.previous.primitivePeak + raw.setupWords
    rw [hs, hp]
    omega
  have hc := gram_cauchy_degree_fft_context_resident d t input hd hP
  have hprim := gram_cauchy_degree_fft_primitive_peak d t input hd hP
  have hw := (gram_cauchy_degree_prepared_setup_bounds d t input).2.1
  have hbound : w.windowResident ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * A +
      (2 : ℕ) ^ 32 * A ^ 2 + 1024 * A := by
    rw [hdecomp]
    exact Nat.add_le_add (Nat.add_le_add hc hprim) hw
  have hout := gram_cauchy_degree_prepared_kernel d t input hd hP
  exact ⟨rfl, hdecomp, hbound, hout.2.2.2.1, hout.2.2.2.2.1⟩

/-- R76/G447: complete frozen same-run scoped-window contract. -/
theorem gram_cauchy_degree_fft_window_endpoint :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let w := gramCauchyDegreeFFTWindowRun d t input
  let a := w.previous.2.2.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages.output
  w.selectedCharge = gramCauchyDegreePreparedSelectedCharge d t input ∧
  w.selectedCharge ≤ (2 : ℕ) ^ 54 * (L ^ 2 + (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 3) ∧
  w.windowResident ≤ 2 * L + (2 : ℕ) ^ 40 * (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A + (2 : ℕ) ^ 32 * A ^ 2 + 1024 * A ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
      (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
      (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
      circleCompletion (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
        (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) := by
  intro d t input hd hP
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let w := gramCauchyDegreeFFTWindowRun d t input
  let W := (d + 1) * (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A
  have he : w.selectedCharge = gramCauchyDegreePreparedSelectedCharge d t input := rfl
  have hfee : w.selectedCharge ≤ (2 : ℕ) ^ 54 * (L ^ 2 + (d + 1) *
      (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 3) := by
    rw [he]
    exact (gram_cauchy_degree_prepared_selected_charge d t input hd hP).2.2
  have hsame := gram_cauchy_degree_fft_window_certificate d t input hd hP
  have hwindow : w.windowResident ≤ 2 * L + (2 : ℕ) ^ 20 * 2 ^ k * A +
      (2 : ℕ) ^ 32 * A ^ 2 + 1024 * A := hsame.2.2.1
  have hN : 2 ^ k ≤ (2 : ℕ) ^ 20 * ((d + 1) * (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2)) := by
    have hh := (gram_cauchy_degree_grid_size d s).2.2.1
    change 2 ^ k ≤ _ at hh
    exact hh.trans_eq (by norm_num; ring)
  have hNterm : 2 ^ k * A ≤ (2 : ℕ) ^ 20 * W := by
    have hh := Nat.mul_le_mul_right A hN
    exact hh.trans_eq (by dsimp only [W]; ring)
  have hscaled : (2 : ℕ) ^ 20 * 2 ^ k * A ≤ (2 : ℕ) ^ 40 * W := by
    calc
      _ = (2 : ℕ) ^ 20 * (2 ^ k * A) := by ring
      _ ≤ (2 : ℕ) ^ 20 * ((2 : ℕ) ^ 20 * W) := Nat.mul_le_mul_left _ hNterm
      _ = _ := by norm_num; ring
  have hnew : w.windowResident ≤ 2 * L + (2 : ℕ) ^ 40 * (d + 1) *
      (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A + (2 : ℕ) ^ 32 * A ^ 2 + 1024 * A := by
    have hh := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hscaled (2 * L))
      ((2 : ℕ) ^ 32 * A ^ 2)) (1024 * A)
    exact (hwindow.trans hh).trans_eq (by dsimp only [W]; ring)
  exact ⟨he, hfee, hnew, hsame.2.2.2.2⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

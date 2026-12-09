import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeFFTWindowResult
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPGramCauchyDegreeFFTWindowRegression
open Polynomial Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

-- Independent complete literal G442.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := gramCauchyDegreeFFTWindowRun d t input
  w.previous.2.2.previous.previous.previous.fftVectorPeak ≤ 32768 * 2 ^ k * (k + s + v + 16) :=
  gram_cauchy_degree_fft_vector_peak
#print axioms gram_cauchy_degree_fft_vector_peak

-- Independent complete literal G443.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := gramCauchyDegreeFFTWindowRun d t input
  gaussianFourStoredTableFootprint w.previous.1.value ≤ 512 * 2 ^ k * (k + s + v + 16) :=
  gram_cauchy_degree_fft_table_footprint
#print axioms gram_cauchy_degree_fft_table_footprint

-- Independent complete literal G444.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := gramCauchyDegreeFFTWindowRun d t input
  w.contextResident ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) :=
  gram_cauchy_degree_fft_context_resident
#print axioms gram_cauchy_degree_fft_context_resident

-- Independent complete literal G445.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := gramCauchyDegreeFFTWindowRun d t input
  w.previous.2.2.previous.primitivePeak ≤ (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 :=
  gram_cauchy_degree_fft_primitive_peak
#print axioms gram_cauchy_degree_fft_primitive_peak

-- Independent complete literal G446.
example :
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
        (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) :=
  gram_cauchy_degree_fft_window_certificate
#print axioms gram_cauchy_degree_fft_window_certificate

-- Independent complete literal G447.
example :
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
        (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) :=
  gram_cauchy_degree_fft_window_endpoint
#print axioms gram_cauchy_degree_fft_window_endpoint

-- Entire prior execution is literally retained, not replaced with a new Q.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (gramCauchyDegreeFFTWindowRun d t input).previous = gramCauchyDegreePreparedRun d t input := rfl

-- The original encoded array is added once to the declared FFT context field.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    let w := gramCauchyDegreeFFTWindowRun d t input
    w.contextResident = input.precision.size + gaussianVectorFootprint input.coefficients +
      w.previous.2.2.previous.previous.fftContextPeak := rfl
example (d t : ℕ) (input : GaussianDyadicArray d) :
    let w := gramCauchyDegreeFFTWindowRun d t input
    w.windowResident = input.precision.size + gaussianVectorFootprint input.coefficients +
      w.previous.2.2.fftSetupWordPeak := rfl

-- Selected fee comes from this complete previous record's four declared parts.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    let w := gramCauchyDegreeFFTWindowRun d t input
    let r := w.previous
    let stages := r.2.2.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    w.selectedCharge = r.1.charge + r.2.1.charge + r.2.2.setupCharge +
      (gaussianFFTControlErase stages).kernel.fftCharge := rfl

-- Active FFT primitive scratch has not vanished from the numeric observer.
example (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let w := gramCauchyDegreeFFTWindowRun d t input
    w.previous.2.2.previous.primitivePeak ≤ w.windowResident := by
  have h := (gram_cauchy_degree_fft_window_certificate d t input hd hP).2.1
  omega

-- The exact polynomial in that same raw fourth output, not a reference producer.
example (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let w := gramCauchyDegreeFFTWindowRun d t input
    let a := w.previous.2.2.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages.output
    ∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
        (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t := by
  exact fun z hz => ((gram_cauchy_degree_fft_window_endpoint d t input hd hP).2.2.2 z hz).1
#print axioms gramCauchyDegreeFFTWindowRun
end Qatlib.Tests.QSPGramCauchyDegreeFFTWindowRegression

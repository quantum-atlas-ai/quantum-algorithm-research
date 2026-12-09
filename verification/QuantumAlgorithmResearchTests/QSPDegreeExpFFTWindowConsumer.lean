import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeExpStageScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeExpStagePeak
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeFFTWindowResult
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Straight composition of the existing frozen R75/R76 endpoints, not a new G.
The actual extracted/sealed array, six-part selected fee, exp-child max and
FFT-window observer belong to the same retained execution. They are separate
scopes, deliberately not summed and renamed a global heap/time bound. -/
set_option autoImplicit false
namespace Qatlib.Tests.QSPDegreeExpFFTWindowConsumer
open Polynomial Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

private theorem live_window_identity (d t : ℕ) (input : GaussianDyadicArray d) :
    let r := gramCauchyDegreeExpOutputRun d t input
    input.precision.size + gaussianVectorFootprint input.coefficients +
      r.1.2.2.previous.previous.previous.previous.fftSetupWordPeak =
        (gramCauchyDegreeFFTWindowRun d t input).windowResident := by
  change input.precision.size + gaussianVectorFootprint input.coefficients +
    (gramCauchyDegreeExpSetupView d t input).2.2.fftSetupWordPeak = _
  rw [degree_exp_setup_view]
  rfl

private theorem materialized_input_identity (d t : ℕ) (input : GaussianDyadicArray d) :
    gaussianArrayInput (gramCauchyDegreeExpOutputRun d t input).2.2.value =
      (gramCauchyDegreePreparedStages d t input).output := by
  rw [degree_exp_output_input, degree_exp_stages]

-- Full literal same-run consumer: not an abstract Q substituted for the returned array.
example (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gramCauchyDegreeGrid d s
    let v := s + (d + 1).size + 2
    let A := k + s + v + 16
    let L := gaussianArrayPayload input
    let r := gramCauchyDegreeExpOutputRun d t input
    let a := r.2.2.value
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
    (gramCauchyDegreeFFTWindowRun d t input).previous = gramCauchyDegreeExpSetupView d t input ∧
    gaussianArrayInput a = (gramCauchyDegreePreparedStages d t input).output ∧
    input.precision.size + gaussianVectorFootprint input.coefficients +
      r.1.2.2.previous.previous.previous.previous.fftSetupWordPeak ≤
        2 * L + (2 : ℕ) ^ 20 * 2 ^ k * A + (2 : ℕ) ^ 32 * A ^ 2 + 1024 * A ∧
    gramCauchyDegreeExpSelectedCharge d t input ≤ (2 : ℕ) ^ 35 * (L ^ 2 + 2 ^ k * A ^ 3) ∧
    r.1.2.2.expScalarPeak ≤ (2 : ℕ) ^ 100 * A ^ 6 ∧
    q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) := by
  have hwindow := (gram_cauchy_degree_fft_window_certificate d t input hd hP).2.2.1
  rw [← live_window_identity d t input] at hwindow
  have hout := degree_exp_stage_output d t input hd hP
  exact ⟨(degree_exp_setup_view d t input).symm, materialized_input_identity d t input,
    hwindow, (degree_exp_stage_selected_charge d t input hd hP).1,
    degree_exp_stage_peak d t input hd hP, hout.2.2.1, hout.2.2.2.1⟩

#print axioms live_window_identity
#print axioms materialized_input_identity
#print axioms degree_exp_stage_output
#print axioms degree_exp_stage_selected_charge
#print axioms degree_exp_stage_peak
#print axioms gram_cauchy_degree_fft_window_certificate
end Qatlib.Tests.QSPDegreeExpFFTWindowConsumer

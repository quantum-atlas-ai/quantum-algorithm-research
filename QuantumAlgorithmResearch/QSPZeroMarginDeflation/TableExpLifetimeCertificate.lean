import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetimePipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Same original output, split children and FFT windows with actual live tables.
All peak scopes are separate; this is not a whole-program memory theorem. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private theorem prior_fft_window_identity (d t : ℕ) (input : GaussianDyadicArray d) :
    input.precision.size + gaussianVectorFootprint input.coefficients +
      (gramCauchyDegreeExpOutputRun d t input).1.2.2.previous.previous.previous.previous.fftSetupWordPeak =
        (gramCauchyDegreeFFTWindowRun d t input).windowResident := by
  change input.precision.size + gaussianVectorFootprint input.coefficients +
    (gramCauchyDegreeExpSetupView d t input).2.2.fftSetupWordPeak = _
  rw [degree_exp_setup_view]
  rfl

/-- G459: new tables supply the same complete finite output and every old scope. -/
theorem table_exp_degree_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let run := gramCauchyDegreeTableExpRun d t input
  let r := run.previous
  let a := r.2.2.value
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  r = gramCauchyDegreeExpOutputRun d t input ∧
  run.expScalarPeak ≤ (2 : ℕ) ^ 72 * A ^ 4 ∧
  gramCauchyDegreeTableExpSelectedCharge d t input ≤ (2 : ℕ) ^ 35 * (L ^ 2 + 2 ^ k * A ^ 3) ∧
  r.1.2.2.expScalarPeak ≤ (2 : ℕ) ^ 100 * A ^ 6 ∧
  input.precision.size + gaussianVectorFootprint input.coefficients +
    r.1.2.2.previous.previous.previous.previous.fftSetupWordPeak ≤
      2 * L + (2 : ℕ) ^ 20 * 2 ^ k * A + (2 : ℕ) ^ 32 * A ^ 2 + 1024 * A ∧
  a = gaussianArrayMaterialize (gramCauchyDegreeOptimizedOutput d t (gaussianArrayInput input)) ∧
  q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), a.coefficients[i.val].1.natAbs.size ≤ a.precision + 2 ∧
    a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2) := by
  intro d t input hd hP
  have he := table_exp_output_previous d t input
  have htable := table_exp_degree_peak d t input
  have hout := degree_exp_stage_output d t input hd hP
  have hsplit := degree_exp_stage_peak d t input hd hP
  have hfee := (degree_exp_stage_selected_charge d t input hd hP).1
  have hwindow := (gram_cauchy_degree_fft_window_certificate d t input hd hP).2.2.1
  rw [← prior_fft_window_identity d t input] at hwindow
  dsimp only
  refine ⟨he, htable, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [table_exp_degree_fee]
    exact hfee
  · rw [he]
    exact hsplit
  · rw [he]
    exact hwindow
  · rw [he]
    exact hout.1
  · rw [he]
    exact hout.2.2.1
  · rw [he]
    exact hout.2.2.2.1
  · rw [he]
    exact hout.2.2.2.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

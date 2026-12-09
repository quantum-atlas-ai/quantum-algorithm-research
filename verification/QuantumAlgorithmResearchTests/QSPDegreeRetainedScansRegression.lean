import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansResult
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeFFTWindowResult
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPDegreeRetainedScansRegression
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

-- Independent complete frozen literal G448.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let w := degreeRetainedScanRun d t input
  let r := w.previous
  let setup := r.1.2.2.previous.previous.previous.previous
  let boundary := setup.previous.previous.previous.previous
  let table := boundary.previous
  let control := table.previous
  let assembly := control.previous
  let reduction := assembly.previous
  let pi := reduction.previous
  let exp := pi.previous
  let split := exp.previous
  let log := split.previous
  let stages := log.stages
  w.previous = gramCauchyDegreeExpOutputRun d t input ∧
  w.selectedCharge = gramCauchyDegreeExpSelectedCharge d t input ∧
  w.retainedCharge = r.1.1.charge + r.1.2.1.charge + setup.setupCharge +
    (gaussianFFTControlErase stages).kernel.fftCharge + r.2.1.charge + r.2.2.charge +
    stages.pointCharge + gaussianFFTControlStageCharge stages + boundary.boundaryCharge +
    log.logCharge + split.splitCharge + exp.extraCharge + pi.piCharge +
    reduction.reductionCharge + assembly.assemblyCharge + control.setupCharge + table.tableCharge :=
  degree_retained_scan_records
#print axioms degree_retained_scan_records

-- Independent complete frozen literal G449.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let w := degreeRetainedScanRun d t input
  w.pointControlCharge ≤ (2 : ℕ) ^ 40 * 2 ^ k * A ^ 3 ∧
  w.logCharge ≤ (2 : ℕ) ^ 94 * 2 ^ k * A ^ 5 :=
  degree_retained_point_log_charge
#print axioms degree_retained_point_log_charge

-- Independent complete frozen literal G450.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := degreeRetainedScanRun d t input
  w.splitExpCharge ≤ (2 : ℕ) ^ 108 * 2 ^ k * (k + s + v + 16) ^ 7 :=
  degree_retained_split_exp_charge
#print axioms degree_retained_split_exp_charge

-- Independent complete frozen literal G451.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := degreeRetainedScanRun d t input
  w.algebraCharge ≤ (2 : ℕ) ^ 104 * 2 ^ k * (k + s + v + 16) ^ 6 :=
  degree_retained_algebra_charge
#print axioms degree_retained_algebra_charge

-- Independent complete frozen literal G452.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := degreeRetainedScanRun d t input
  w.tableCharge ≤ (2 : ℕ) ^ 90 * 2 ^ k * (k + s + v + 16) ^ 5 :=
  degree_retained_table_charge
#print axioms degree_retained_table_charge

-- Independent complete frozen literal G453.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let w := degreeRetainedScanRun d t input
  let a := w.previous.2.2.value
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  w.retainedCharge ≤ (2 : ℕ) ^ 112 * (L ^ 2 + 2 ^ k * A ^ 7) ∧
  w.retainedCharge ≤ (2 : ℕ) ^ 132 * (L ^ 2 + (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 7) ∧
  q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), a.coefficients[i.val].1.natAbs.size ≤ a.precision + 2 ∧
    a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2) :=
  degree_retained_scan_endpoint
#print axioms degree_retained_scan_endpoint

-- The actual entire extracted/sealed execution, not a reference polynomial.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (degreeRetainedScanRun d t input).previous = gramCauchyDegreeExpOutputRun d t input := rfl
example (d t : ℕ) (input : GaussianDyadicArray d) :
    let w := degreeRetainedScanRun d t input
    w.retainedCharge = w.selectedCharge + w.pointControlCharge + w.logCharge +
      w.splitExpCharge + w.algebraCharge + w.tableCharge := rfl

-- Adding retained groups cannot erase the actual six-part selected fee.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (degreeRetainedScanRun d t input).selectedCharge ≤
      (degreeRetainedScanRun d t input).retainedCharge := by
  let w := degreeRetainedScanRun d t input
  have h : w.retainedCharge = w.selectedCharge + w.pointControlCharge + w.logCharge +
    w.splitExpCharge + w.algebraCharge + w.tableCharge := rfl
  change w.selectedCharge ≤ w.retainedCharge
  omega

-- Same actual output/input representation survives the richer fee view.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    gaussianArrayInput (degreeRetainedScanRun d t input).previous.2.2.value =
      (gramCauchyDegreePreparedStages d t input).output := by
  change gaussianArrayInput (gramCauchyDegreeExpOutputRun d t input).2.2.value = _
  rw [degree_exp_output_input, degree_exp_stages]

-- Broader declared fee and earlier FFT-window scope are kept separate.
example (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gramCauchyDegreeGrid d s
    let v := s + (d + 1).size + 2
    let A := k + s + v + 16
    let w := degreeRetainedScanRun d t input
    w.retainedCharge ≤ (2 : ℕ) ^ 112 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 7) ∧
      input.precision.size + gaussianVectorFootprint input.coefficients +
        w.previous.1.2.2.previous.previous.previous.previous.fftSetupWordPeak ≤
          2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * A + (2 : ℕ) ^ 32 * A ^ 2 + 1024 * A := by
  have hf := (degree_retained_scan_endpoint d t input hd hP).1
  have hw := (gram_cauchy_degree_fft_window_certificate d t input hd hP).2.2.1
  have he : input.precision.size + gaussianVectorFootprint input.coefficients +
      (degreeRetainedScanRun d t input).previous.1.2.2.previous.previous.previous.previous.fftSetupWordPeak =
        (gramCauchyDegreeFFTWindowRun d t input).windowResident := by
    change input.precision.size + gaussianVectorFootprint input.coefficients +
      (gramCauchyDegreeExpSetupView d t input).2.2.fftSetupWordPeak = _
    rw [degree_exp_setup_view]
    rfl
  rw [← he] at hw
  exact ⟨hf, hw⟩
#print axioms degreeRetainedScanRun
end Qatlib.Tests.QSPDegreeRetainedScansRegression

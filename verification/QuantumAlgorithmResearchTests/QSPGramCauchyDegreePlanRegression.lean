import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreePaidScans
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPGramCauchyDegreePlanRegression
open Polynomial Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

-- Independent complete literal G431.
example :
  ∀ d t : ℕ,
  (gramCauchyDegreePlanTrace d t).value = gramCauchyDegreePlanValues d t ∧
  (gramCauchyDegreePlan d t).value = gramCauchyDegreePlanValues d t ∧
  (gramCauchyDegreePlanTrace d t).steps.length = 43 :=
  gram_cauchy_degree_plan_values
#print axioms gram_cauchy_degree_plan_values

-- Independent complete literal G432.
example :
  ∀ d t : ℕ,
  let m := (d + 1).size
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + m + 2
  let A := k + s + v + 16
  (gramCauchyDegreePlan d t).charge ≤ 4096 + 8 * m + 512 * (t + m + 16).size ∧
  (gramCauchyDegreePlan d t).charge ≤ (2 : ℕ) ^ 16 * A :=
  gram_cauchy_degree_plan_charge
#print axioms gram_cauchy_degree_plan_charge

-- Independent complete literal G433.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let r := gramCauchyDegreePreparedRun d t input
  r.1.value = gramCauchyDegreePlanValues d t ∧
  r.2.1 = gaussianBinarySourceArray d r.1.value.first input ∧
  r.2.2.previous = generalFloorPreparedFFTPrimitiveRun d r.1.value r.2.1.values ∧
  r.2.2.setupCharge = (gaussianOuterSetupScan r.1.value).charge ∧
  r.2.2.setupWords = gaussianOuterSetupWords (gaussianOuterSetupScan r.1.value).value ∧
  r.2.2.fftSetupWordPeak = r.2.2.previous.fftWordPeak + r.2.2.setupWords :=
  gram_cauchy_degree_prepared_records
#print axioms gram_cauchy_degree_prepared_records

-- Independent complete literal G434.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let r := gramCauchyDegreePreparedRun d t input
  let stages := gramCauchyDegreePreparedStages d t input
  let b := gramCauchyDegreeSourceRun d t input
  let a := stages.output
  r.2.1 = b.source ∧
  HEq (gaussianFFTControlErase stages).kernel b.kernel ∧
  a = gramCauchyDegreeOptimizedOutput d t (gaussianArrayInput input) ∧
  (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
      (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
      (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
      circleCompletion (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
        (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
    (a.imagNumerator i).natAbs.size ≤ a.precision + 2) :=
  gram_cauchy_degree_prepared_kernel
#print axioms gram_cauchy_degree_prepared_kernel

-- Independent complete literal G435.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let r := gramCauchyDegreePreparedRun d t input
  r.2.2.setupCharge ≤ (2 : ℕ) ^ 20 * A ∧
  r.2.2.setupWords ≤ 1024 * A ∧
  (gaussianOuterSetupLifetime r.1.value).previous.charge = r.2.2.setupCharge ∧
  (gaussianOuterSetupLifetime r.1.value).peak ≤ (2 : ℕ) ^ 16 * A :=
  gram_cauchy_degree_prepared_setup_bounds
#print axioms gram_cauchy_degree_prepared_setup_bounds

-- Independent complete literal G436.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let r := gramCauchyDegreePreparedRun d t input
  let stages := gramCauchyDegreePreparedStages d t input
  gramCauchyDegreePreparedSelectedCharge d t input =
    r.1.charge + r.2.1.charge + r.2.2.setupCharge + (gaussianFFTControlErase stages).kernel.fftCharge ∧
  gramCauchyDegreePreparedSelectedCharge d t input ≤ (2 : ℕ) ^ 34 * (L ^ 2 + 2 ^ k * A ^ 3) ∧
  gramCauchyDegreePreparedSelectedCharge d t input ≤ (2 : ℕ) ^ 54 * (L ^ 2 + (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 3) :=
  gram_cauchy_degree_prepared_selected_charge
#print axioms gram_cauchy_degree_prepared_selected_charge

-- Concrete paid integer plans: no FFT execution or native_decide is needed.
example : (gramCauchyDegreePlan 17 15).value.k = 39 := by decide
example : (gramCauchyDegreePlanTrace 0 0).steps.length = 43 := rfl
example : (gramCauchyDegreePlan 0 0).value.s = 5 := by decide
example : (gramCauchyDegreePlan 0 0).value.k = 26 := by decide

-- The prepared numerical consumer is fed this paid plan, not a reference plan.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (gramCauchyDegreePreparedRun d t input).1 = gramCauchyDegreePlan d t := rfl
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (gramCauchyDegreePreparedRun d t input).2.1 =
      gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input := rfl

-- Entire previous-record equality also preserves the existing FFT-word observer;
-- the new setup observer must not silently replace or erase this old field.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (gramCauchyDegreePreparedRun d t input).2.2.previous.fftWordPeak =
      (generalFloorPreparedFFTPrimitiveRun d (gramCauchyDegreePlan d t).value
        (gramCauchyDegreePreparedRun d t input).2.1.values).fftWordPeak := by
  exact congrArg GaussianFFTPrimitiveExtension.fftWordPeak
    (gram_cauchy_degree_prepared_records d t input).2.2.1

-- Original P and the polynomial actually returned inside this full raw record.
example (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let r := gramCauchyDegreePreparedRun d t input
    let a := r.2.2.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages.output
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
        (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t) := by
  have h := gram_cauchy_degree_prepared_kernel d t input hd hP
  exact ⟨h.2.2.2.1, fun z hz => (h.2.2.2.2.1 z hz).1⟩
#print axioms gramCauchyDegreePlanTrace
#print axioms gramCauchyDegreePlan
#print axioms gramCauchyDegreePreparedRun
#print axioms gramCauchyDegreePreparedStages
#print axioms gramCauchyDegreePreparedSelectedCharge
end Qatlib.Tests.QSPGramCauchyDegreePlanRegression

import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeExpStageScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeExpStagePeak
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPDegreeExpStageRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped Matrix.Norms.L2Operator

-- G437: independent complete literal.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let r := gramCauchyDegreeExpPreparedRun d t input
  r.1.value = gramCauchyDegreePlanValues d t ∧
  r.2.2.previous = generalFloorPreparedSetupGenerationRun d r.1.value r.2.1.values ∧
  r.2.2.previous.previous.previous.previous = generalFloorPreparedSetupLiveRun d r.1.value r.2.1.values ∧
  gramCauchyDegreeExpSetupView d t input = gramCauchyDegreePreparedRun d t input ∧
  gramCauchyDegreeExpStages d t input = gramCauchyDegreePreparedStages d t input :=
  degree_exp_stage_records
#print axioms degree_exp_stage_records

-- G438: independent complete literal.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let run := gramCauchyDegreeExpOutputRun d t input
  let a := run.2.2.value
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  a = gaussianArrayMaterialize (gramCauchyDegreeOptimizedOutput d t (gaussianArrayInput input)) ∧
  gaussianArrayInput a = (gramCauchyDegreeExpStages d t input).output ∧
  q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), a.coefficients[i.val].1.natAbs.size ≤ a.precision + 2 ∧
    a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2) :=
  degree_exp_stage_output
#print axioms degree_exp_stage_output

-- G439: independent complete literal.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let r := gramCauchyDegreeExpOutputRun d t input
  let stages := gramCauchyDegreeExpStages d t input
  r.1.1.value = gramCauchyDegreePlanValues d t ∧
  r.2.1 = gaussianBinaryExtract d r.1.1.value.k r.1.1.value.exponent stages.fourth.binary.run.values ∧
  r.2.2 = gaussianBoundarySeal r.2.1.output ∧
  gramCauchyDegreeExpSelectedCharge d t input =
    gramCauchyDegreePreparedSelectedCharge d t input + r.2.1.charge + r.2.2.charge :=
  degree_exp_stage_fee_records
#print axioms degree_exp_stage_fee_records

-- G440: independent complete literal.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  gramCauchyDegreeExpSelectedCharge d t input ≤ (2 : ℕ) ^ 35 * (L ^ 2 + 2 ^ k * A ^ 3) ∧
  gramCauchyDegreeExpSelectedCharge d t input ≤ (2 : ℕ) ^ 55 * (L ^ 2 + (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 3) :=
  degree_exp_stage_selected_charge
#print axioms degree_exp_stage_selected_charge

-- G441: independent complete literal.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  (gramCauchyDegreeExpOutputRun d t input).1.2.2.expScalarPeak ≤
    (2 : ℕ) ^ 100 * (k + s + v + 16) ^ 6 :=
  degree_exp_stage_peak
#print axioms degree_exp_stage_peak

-- Actual paid plan, not a changed tolerance or the larger original grid.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (gramCauchyDegreeExpOutputRun d t input).1.1.value.s = t + 5 := rfl
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (gramCauchyDegreeExpOutputRun d t input).2.2.value.precision =
      (gramCauchyDegreePlan d t).value.exponent := rfl
-- New live split results are the actual inputs to the final FFT.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    let r := gramCauchyDegreeExpPreparedRun d t input
    let p := r.1.value
    let w := (gaussianOuterSetupLifetime p).previous.value
    let stages := gramCauchyDegreeExpStages d t input
    stages.fourth = (gaussianFFTPrimitiveLive w.lastDen p.k
      (gaussianScanFFTStorage p.last p.k).previous.previous
      (gaussianExpLiveSplitArray p.half w.splitBound p.last stages.third.binary.run.values).previous.previous.previous.previous.previous.previous.values).previous.previous := rfl

-- The returned array reads this execution's fourth FFT, at the same coefficient.
example (d t : ℕ) (input : GaussianDyadicArray d) (i : Fin (d + 1)) :
    let a := (gramCauchyDegreeExpOutputRun d t input).2.2.value
    let stages := gramCauchyDegreeExpStages d t input
    a.coefficients[i.val] = (stages.output.realNumerator i, stages.output.imagNumerator i) := by
  dsimp only
  rw [degree_exp_output_materialize]
  simp only [gaussianArrayMaterialize, Vector.getElem_ofFn]
-- Copy/header fees cannot disappear even on totalized zero-degree inputs.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    let r := gramCauchyDegreeExpOutputRun d t input
    r.2.1.charge + r.2.2.charge ≤ gramCauchyDegreeExpSelectedCharge d t input := by
  rw [degree_exp_selected_charge_eq]
  omega
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (gramCauchyDegreeExpOutputRun 0 t input).2.2.value =
      gaussianArrayMaterialize (gramCauchyDegreeExpStages 0 t input).output :=
  degree_exp_output_materialize 0 t input
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (gramCauchyDegreeExpOutputRun d t input).1.2.2.expScalarPeak =
      (gramCauchyDegreeExpPreparedRun d t input).2.2.expScalarPeak := rfl
end Qatlib.Tests.QSPDegreeExpStageRegression

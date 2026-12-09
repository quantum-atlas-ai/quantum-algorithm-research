import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetimeCertificate
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPTableExpLifetimeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G454: independent full literal consumer.
example : (∀ (a B b : ℕ) (x : GaussianDyadicScalar),
    (gaussianTableFullExp a x B b).previous = gaussianScanIntegerExp a x B b) ∧
  (∀ (pi : GaussianLogFraction) (b level j : ℕ),
    (gaussianTableExpEntry pi b level j).previous = gaussianScanDirectTwiddle pi b level j) ∧
  (∀ (pi : GaussianLogFraction) (b level : ℕ),
    (gaussianTableExpRow pi b level).previous = gaussianScanTwiddleRow pi b level) ∧
  (∀ (b k : ℕ), (gaussianTableExpStorage b k).previous = gaussianScanFFTStorage b k) :=
  table_exp_lifetime_records
#print axioms table_exp_lifetime_records

-- G455: independent full literal consumer.
example : ∀ (b level j W : ℕ), GaussianDirectPhaseWorkBounded b level j W →
  (gaussianTableExpEntry (gaussianIntegerPi (b + 4)) b level j).expScalarPeak ≤
    128 * (b + 85) * (W + 32) + 1048576 * (W + 32) ^ 2 :=
  table_exp_entry_work_peak
#print axioms table_exp_entry_work_peak

-- G456: independent full literal consumer.
example : ∀ (b level : ℕ) (j : Fin (2 ^ level)),
  let r := gaussianTableExpEntry (gaussianIntegerPi (b + 4)) b level j.val
  r.previous = gaussianScanDirectTwiddle (gaussianIntegerPi (b + 4)) b level j.val ∧
  GaussianScalarBits r.previous.value (b + 1) ∧
  r.previous.charge ≤ (2 : ℕ) ^ 46 * (b + level + 88) ^ 5 ∧
  r.expScalarPeak ≤ (2 : ℕ) ^ 44 * (b + level + 88) ^ 4 :=
  table_exp_entry_certificate
#print axioms table_exp_entry_certificate

-- G457: independent full literal consumer.
example : ∀ (b k : ℕ),
  let r := gaussianTableExpStorage b k
  r.previous = gaussianScanFFTStorage b k ∧
  r.previous.tableCharge ≤ (2 : ℕ) ^ 52 * 2 ^ k * (b + k + 88) ^ 5 ∧
  r.expScalarPeak ≤ (2 : ℕ) ^ 44 * (b + k + 88) ^ 4 ∧
  (k = 0 → r.expScalarPeak = 0) ∧
  (∀ (l : Fin k) (j : Fin (2 ^ l.val)),
    (gaussianTableExpEntry (gaussianIntegerPi (b + 4)) b l.val j.val).expScalarPeak ≤ r.expScalarPeak) :=
  table_exp_storage_certificate
#print axioms table_exp_storage_certificate

-- G458: independent full literal consumer.
example : (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
    (generalFloorPreparedTableExpRun d p source).previous = generalFloorPreparedExpStageRun d p source) ∧
  (∀ (d t : ℕ) (input : GaussianDyadicArray d),
    (gramCauchyDegreeTableExpRun d t input).previous = gramCauchyDegreeExpOutputRun d t input ∧
    gramCauchyDegreeTableExpSelectedCharge d t input = gramCauchyDegreeExpSelectedCharge d t input) :=
  table_exp_pipeline_records
#print axioms table_exp_pipeline_records

-- G459: independent full literal consumer.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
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
    a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2) :=
  table_exp_degree_certificate
#print axioms table_exp_degree_certificate

-- First FFT: actual paid padding and actual paid table feed the new interpreter.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let w := (gaussianOuterSetupLifetime p).previous.value
    let r := (generalFloorPreparedTableExpRun d p source).previous.previous.previous.previous.previous.previous.previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.first = (gaussianFFTPrimitiveLivePositive w.firstDen p.k
      (gaussianTableExpStorage p.first p.k).previous.previous.previous
      ((gaussianBoundaryPad d w.count source).values.cast w.count_eq)).previous.previous := rfl

-- The new third FFT consumes the actual second FFT's half-bin values.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let w := (gaussianOuterSetupLifetime p).previous.value
    let r := (generalFloorPreparedTableExpRun d p source).previous.previous.previous.previous.previous.previous.previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.third = (gaussianFFTPrimitiveLivePositive w.halfDen p.k
      (gaussianTableExpStorage p.half p.k).previous.previous.previous
      (gaussianBinaryHalfBins p.k stages.second.binary.run.values).values).previous.previous := rfl
-- The last FFT consumes the actual split array and its own paid table.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let w := (gaussianOuterSetupLifetime p).previous.value
    let r := (generalFloorPreparedTableExpRun d p source).previous.previous.previous.previous.previous.previous.previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.fourth = (gaussianFFTPrimitiveLive w.lastDen p.k
      (gaussianTableExpStorage p.last p.k).previous.previous.previous
      (gaussianExpLiveSplitArray p.half w.splitBound p.last stages.third.binary.run.values).previous.previous.previous.previous.previous.previous.values).previous.previous := rfl
-- Second FFT: the new first result actually supplies defect conversion and log.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let w := (gaussianOuterSetupLifetime p).previous.value
    let r := (generalFloorPreparedTableExpRun d p source).previous.previous.previous.previous.previous.previous.previous.previous
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    let setup := gaussianBinaryDefectSetup p.first p.s
    let defectRuns := stages.first.binary.run.values.map (gaussianDefectCoreLive setup.scale setup.dc)
    let defects := defectRuns.map (fun z => z.previous)
    let inputs := defects.map (fun z => gaussianScanIntToNat z.value)
    let logs := gaussianLogArrayLive w.logScale p.log (inputs.map (fun z => z.value))
    stages.second = (gaussianFFTPrimitiveLive w.logDen p.k
      (gaussianTableExpStorage p.log p.k).previous.previous.previous logs.previous.values).previous.previous := rfl



-- Empty tables still run shared pi, but contain no exponential invocation.
example (b : ℕ) : (gaussianTableExpStorage b 0).expScalarPeak = 0 :=
  (table_exp_storage_certificate b 0).2.2.2.1 rfl
example (b : ℕ) : (gaussianTableExpStorage b 0).previous.previous.piCharge =
    (gaussianScanPi (b + 4)).charge := rfl
-- Total old semantics, including signed numerators and a zero denominator.
example (b level j : ℕ) : (gaussianTableExpEntry ⟨-7, 0⟩ b level j).previous =
    gaussianScanDirectTwiddle ⟨-7, 0⟩ b level j := table_exp_entry_previous _ _ _ _

-- Phase finish consumes this new exp's output directly.
example (pi : GaussianLogFraction) (b level j : ℕ) :
    (gaussianTableExpEntry pi b level j).previous.value =
      (gaussianScanPhaseFinish (b + 4) b
        (gaussianTableFullExp (b + 4)
          (0, (gaussianScanPhaseAngle pi (b + 4) level j).value) 8 (b + 4)).previous.value.value).value := by
  simp only [gaussianTableExpEntry, gaussianScanNatAdd]
example (pi : GaussianLogFraction) (b level : ℕ) :
    (gaussianTableExpRow pi b level).previous.value.size = 2 ^ level := by
  rw [table_exp_row_previous, gaussian_scan_twiddle_row_value]
  simp
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (gramCauchyDegreeTableExpRun d t input).expScalarPeak ≤
      (2 : ℕ) ^ 72 * (gramCauchyDegreeGrid d (t + 5) + (t + 5) + (t + 5 + (d + 1).size + 2) + 16) ^ 4 :=
  table_exp_degree_peak d t input
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (gramCauchyDegreeTableExpRun 0 t input).previous = gramCauchyDegreeExpOutputRun 0 t input :=
  table_exp_output_previous 0 t input
end Qatlib.Tests.QSPTableExpLifetimeRegression

import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimeCertificate
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPTableGenerationLifetimeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped Matrix.Norms.L2Operator

-- G469: independent complete literal type.
example : ∀ (pi : GaussianLogFraction) (p level j : ℕ),
  let r := tableGenerationAngle pi p level j
  let S := p + level + j.size + pi.numerator.natAbs.size + pi.denominator.size + 16
  r.previous = gaussianScanPhaseAngle pi p level j ∧
  p.size + level.size + j.size + pi.numerator.natAbs.size + pi.denominator.size + 5 ≤ r.peak ∧
  tableGenerationWord r.previous.value ≤ r.peak ∧ r.peak ≤ (2 : ℕ) ^ 20 * S ^ 2 :=
  table_generation_angle_certificate
#print axioms table_generation_angle_certificate

-- G470: independent complete literal type.
example : ∀ (b : ℕ) (x : GaussianDyadicScalar),
  let r := tableGenerationFinish b x
  r.previous = gaussianScanPhaseFinish (b + 4) b x ∧
  b.size + tableGenerationPairWords x ≤ r.peak ∧ tableGenerationPairWords r.previous.value ≤ r.peak ∧
  GaussianScalarBits r.previous.value (b + 1) ∧
  r.peak ≤ (2 : ℕ) ^ 20 * (x.1.natAbs.size + x.2.natAbs.size + b + 16) ^ 2 :=
  table_generation_finish_certificate
#print axioms table_generation_finish_certificate

-- G471: independent complete literal type.
example : ∀ (pi : GaussianLogFraction) (b level j : ℕ),
  let r := tableGenerationEntry pi b level j
  r.previous = gaussianTableExpEntry pi b level j ∧
  r.previous.expScalarPeak ≤ r.peak ∧
  tableGenerationPairWords r.previous.previous.value ≤ r.peak :=
  table_generation_entry_records
#print axioms table_generation_entry_records

-- G472: independent complete literal type.
example : ∀ (b level : ℕ) (j : Fin (2 ^ level)),
  let r := tableGenerationEntry (gaussianIntegerPi (b + 4)) b level j.val
  r.previous = gaussianTableExpEntry (gaussianIntegerPi (b + 4)) b level j.val ∧
  GaussianScalarBits r.previous.previous.value (b + 1) ∧
  r.previous.previous.charge ≤ (2 : ℕ) ^ 46 * (b + level + 88) ^ 5 ∧
  r.peak ≤ (2 : ℕ) ^ 56 * (b + level + 88) ^ 4 :=
  table_generation_entry_certificate
#print axioms table_generation_entry_certificate

-- G473: independent complete literal type.
example : ∀ (b k : ℕ),
  let r := tableGenerationStorage b k
  r.previous = gaussianTableExpStorage b k ∧
  r.peak ≤ 8 * 2 ^ k * (2 * b + k + 16) + (2 : ℕ) ^ 60 * (b + k + 88) ^ 4 ∧
  gaussianStoredTableFootprint r.previous.previous.previous.previous ≤ r.peak ∧
  r.previous.expScalarPeak ≤ r.peak ∧
  (∀ (l : Fin k) (j : Fin (2 ^ l.val)),
    (tableGenerationEntry (gaussianIntegerPi (b + 4)) b l.val j.val).peak ≤ r.peak) :=
  table_generation_storage_certificate
#print axioms table_generation_storage_certificate

-- G474: independent complete literal type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let actual := tableGenerationRetainedRun d t input
  let w := actual.previous
  let run := w.previous
  let r := run.previous
  let a := r.2.2.value
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  actual.previous = tableExpRetainedRun d t input ∧
  actual.peak ≤ 2 * L + (2 : ℕ) ^ 20 * 2 ^ k * A + (2 : ℕ) ^ 92 * A ^ 4 ∧
  w.ledger.retainedCharge ≤ (2 : ℕ) ^ 112 * (L ^ 2 + 2 ^ k * A ^ 7) ∧
  w.ledger.retainedCharge ≤ (2 : ℕ) ^ 132 * (L ^ 2 + (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 7) ∧
  run.expScalarPeak ≤ (2 : ℕ) ^ 72 * A ^ 4 ∧
  r.1.2.2.expScalarPeak ≤ (2 : ℕ) ^ 100 * A ^ 6 ∧
  input.precision.size + gaussianVectorFootprint input.coefficients +
    r.1.2.2.previous.previous.previous.previous.fftSetupWordPeak ≤
      2 * L + (2 : ℕ) ^ 20 * 2 ^ k * A + (2 : ℕ) ^ 32 * A ^ 2 + 1024 * A ∧
  q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), a.coefficients[i.val].1.natAbs.size ≤ a.precision + 2 ∧
    a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2) :=
  table_generation_retained_certificate
#print axioms table_generation_retained_certificate

example (b : ℕ) : (tableGenerationDropFour b (-7)).previous.value = -1 := by
  rfl
example : (tableGenerationDropFour 3 (-33)).previous.value = -3 := by decide
example : (tableGenerationDropFour 3 32).previous.value = 2 := by decide
example : (tableGenerationAngle ⟨1,0⟩ 1 0 0).previous.value = 0 := by decide
example (b : ℕ) (x : GaussianDyadicScalar) :
    (tableGenerationFinish b x).previous.charge = (gaussianScanPhaseFinish (b+4) b x).charge :=
  congrArg GaussianScanResult.charge (table_generation_finish_previous b x)
example (b : ℕ) : 0 < (tableGenerationStorage b 0).peak := by
  rw [table_generation_storage_peak_eq]; omega
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (tableGenerationRetainedRun d t input).previous.entries.length = 17 := by
  rw [table_generation_retained_previous]; exact (table_exp_retained_coverage d t input).1

end Qatlib.Tests.QSPTableGenerationLifetimeRegression

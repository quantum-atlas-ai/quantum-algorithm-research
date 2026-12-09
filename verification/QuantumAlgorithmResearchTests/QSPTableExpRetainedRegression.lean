import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpRetained
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPTableExpRetainedRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped Matrix.Norms.L2Operator

-- G460: independent full literal type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let w := tableExpRetainedRun d t input
  w.previous = gramCauchyDegreeTableExpRun d t input ∧
  w.ledger = degreeRetainedScanRun d t input ∧
  w.ledger.previous = w.previous.previous :=
  table_exp_retained_records
#print axioms table_exp_retained_records

-- G461: independent full literal type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let w := tableExpRetainedRun d t input
  w.entries.length = 17 ∧
  w.entries.sum = w.ledger.retainedCharge ∧
  (∀ c ∈ w.entries, c ≤ w.ledger.retainedCharge) ∧
  w.ledger.selectedCharge ≤ w.ledger.retainedCharge :=
  table_exp_retained_coverage
#print axioms table_exp_retained_coverage

-- G462: independent full literal type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let w := tableExpRetainedRun d t input
  let run := w.previous
  let r := run.previous
  let a := r.2.2.value
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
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
  table_exp_retained_certificate
#print axioms table_exp_retained_certificate

-- Only the actual new producer runs; the same output and counters remain.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (tableExpRetainedRun d t input).previous = gramCauchyDegreeTableExpRun d t input := rfl
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (tableExpRetainedRun d t input).ledger.previous.2.2.value =
      (tableExpRetainedRun d t input).previous.previous.2.2.value := rfl
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (tableExpRetainedRun d t input).entries.length = 17 := rfl
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (tableExpRetainedRun d t input).ledger.selectedCharge =
      gramCauchyDegreeTableExpSelectedCharge d t input := rfl
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (tableExpRetainedRun 0 t input).ledger = degreeRetainedScanRun 0 t input :=
  table_exp_retained_ledger 0 t input
end Qatlib.Tests.QSPTableExpRetainedRegression

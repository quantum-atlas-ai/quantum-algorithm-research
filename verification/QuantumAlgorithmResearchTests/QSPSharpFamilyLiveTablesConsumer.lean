import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpRetained
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramSharpAnnulusZeros
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! A genuine integer-array instance links the mathematical boundary family to
new table generation and the same actual sealed output. No new G or producer.
The three numerical windows remain separate from global heap/time. -/
set_option autoImplicit false
namespace Qatlib.Tests.QSPSharpFamilyLiveTablesConsumer
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped Matrix.Norms.L2Operator

private def sharpFiniteInput (d : ℕ) : GaussianDyadicArray d :=
  ⟨1, Vector.ofFn (fun i : Fin (d + 1) =>
    ((if i = 0 then (1 : ℤ) else 0) + (if i = Fin.last d then 1 else 0), 0))⟩

private theorem sharp_finite_input_decode (d : ℕ) :
    gaussianDyadicDecode (gaussianArrayInput (sharpFiniteInput d)) = gramSharpCoefficients d := by
  funext i
  dsimp only [gaussianDyadicDecode, gaussianArrayInput, sharpFiniteInput,
    Vector.getElem_ofFn, gramSharpCoefficients]
  split_ifs <;> apply Complex.ext <;> simp_all [Fin.last]
  norm_num

private theorem sharp_finite_input_promise (d : ℕ) :
    ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput (sharpFiniteInput d)))).eval z‖ ≤ 1 := by
  rw [sharp_finite_input_decode]
  exact (gram_sharp_family_certificate d).2.2.1

-- Constant degree-zero input is literally 1, not two different captured functions.
example : gaussianDyadicDecode (gaussianArrayInput (sharpFiniteInput 0)) 0 = 1 := by
  rw [sharp_finite_input_decode]
  norm_num [gramSharpCoefficients]

-- The very same encoded input has the actual spectral-profile obstruction.
example (d : ℕ) (η ρ : ℝ) (hd : 0 < d) (hη : 0 < η) (hη1 : η ≤ 1 / 8)
    (hρ : 16 * gramCauchyAnnulusWidth d η ≤ ρ) :
    ∃ z : ℂ, z ≠ 0 ∧ Real.exp (-ρ) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp ρ ∧
      gramCauchyAnnulusProfile
        (gaussianDyadicDecode (gaussianArrayInput (sharpFiniteInput d))) η z = 0 := by
  rw [sharp_finite_input_decode]
  exact (gram_sharp_annulus_obstruction d η ρ hd hη hη1 hρ).2.2.1

-- All declared resource/output clauses are applied to the actual encoded family;
-- the caller supplies neither the circle promise nor intermediate work budgets.
example : ∀ (d t : ℕ), 0 < d →
  let input := sharpFiniteInput d
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let w := tableExpRetainedRun d t input
  let run := w.previous
  let r := run.previous
  let a := r.2.2.value
  let p := generalFloorInput (gramSharpCoefficients d)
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
    a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2) := by
  intro d t hd
  have h := table_exp_retained_certificate d t (sharpFiniteInput d) hd (sharp_finite_input_promise d)
  rw [sharp_finite_input_decode] at h
  exact h

-- The ledger's array and the actual new-table producer's array are identical.
example (d t : ℕ) :
    let w := tableExpRetainedRun d t (sharpFiniteInput d)
    w.ledger.previous.2.2.value = w.previous.previous.2.2.value := rfl

#print axioms sharp_finite_input_decode
#print axioms table_exp_retained_certificate
#print axioms gram_sharp_annulus_obstruction
end Qatlib.Tests.QSPSharpFamilyLiveTablesConsumer

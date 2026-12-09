import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeGridScans
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPGramCauchyDegreeGridRegression
open Polynomial Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

-- Independent complete literal G425.
example :
  ∀ d s : ℕ,
  1 ≤ gramCauchyDegreeGrid d s ∧ 2 * d < 2 ^ gramCauchyDegreeGrid d s ∧
  2 ^ gramCauchyDegreeGrid d s ≤ 1048576 * (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) ∧
  gaussianSqrtGrid d s = gramCauchyDegreeGrid d s + (d + 1).size ∧
  2 ^ gaussianSqrtGrid d s = 2 ^ gramCauchyDegreeGrid d s * 2 ^ (d + 1).size :=
  gram_cauchy_degree_grid_size
#print axioms gram_cauchy_degree_grid_size

-- Independent complete literal G426.
example :
  ∀ (d s : ℕ) (p : Fin (d + 1) → ℂ), 0 < d → 5 ≤ s →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  let η := 1 / (2 : ℝ) ^ s
  let M := generalFloorScale p
  let k := gramCauchyDegreeGrid d s
  gramCauchyFFTSampleBound d M η ≤ ((2 ^ k : ℕ) : ℝ) ∧
  gramCauchyFFTErrorBound d M η k ≤ η / (128 * M * (d + 1 : ℕ)) :=
  gram_cauchy_degree_grid_budget
#print axioms gram_cauchy_degree_grid_budget

-- Independent complete literal G427.
example :
  ∀ (d s : ℕ) (p : Fin (d + 1) → ℂ), 0 < d → 5 ≤ s →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  let k := gramCauchyDegreeGrid d s
  let η := 1 / (2 : ℝ) ^ s
  (generalFloorOutput p η k).natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (generalFloorInput p) (generalFloorOutput p η k) z ≤ 2 / (2 : ℝ) ^ s ∧
    ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z)ᴴ *
      circleCompletion (generalFloorInput p) (generalFloorOutput p η k) z - 1‖ ≤ 2 / (2 : ℝ) ^ s) :=
  gram_cauchy_degree_grid_reference
#print axioms gram_cauchy_degree_grid_reference

-- Independent complete literal G428.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let a := gramCauchyDegreeFiniteOutput d t input
  (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (generalFloorInput (gaussianDyadicDecode input))
      (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
      (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
      circleCompletion (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
    (a.imagNumerator i).natAbs.size ≤ a.precision + 2) :=
  gram_cauchy_degree_grid_finite
#print axioms gram_cauchy_degree_grid_finite

-- Independent complete literal G429.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let a := gramCauchyDegreeOptimizedOutput d t input
  (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (generalFloorInput (gaussianDyadicDecode input))
      (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
      (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
      circleCompletion (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
    (a.imagNumerator i).natAbs.size ≤ a.precision + 2) :=
  gram_cauchy_degree_grid_optimized
#print axioms gram_cauchy_degree_grid_optimized

-- Independent complete literal G430.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let r := gramCauchyDegreeSourceRun d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode r.kernel.output)
  r.kernel.output = gramCauchyDegreeOptimizedOutput d t (gaussianArrayInput input) ∧
  q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  r.charge ≤ (2 : ℕ) ^ 33 * (L ^ 2 + 2 ^ k * A ^ 3) ∧
  r.charge ≤ (2 : ℕ) ^ 53 * (L ^ 2 + (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 3) :=
  gram_cauchy_degree_grid_source_charge
#print axioms gram_cauchy_degree_grid_source_charge

-- Kernel-checked examples of the actual pure Nat selector, not native_decide.
example : gramCauchyDegreeGrid 17 20 = 39 := by decide
example : gaussianSqrtGrid 17 20 = 44 := by decide
example : gramCauchyDegreeGrid 0 0 = 22 := by decide
example : 2 ^ gaussianSqrtGrid 17 20 = 32 * 2 ^ gramCauchyDegreeGrid 17 20 := by decide

-- Both finite wrappers return the precision of their actually selected fourth FFT.
example (d t : ℕ) (input : GaussianDyadicInput d) :
    (gramCauchyDegreeFiniteOutput d t input).precision =
      (gaussianFourierPrecisions (gramCauchyDegreeGrid d (t + 5)) (t + 5)
        (t + 5 + (d + 1).size + 2)).last + gramCauchyDegreeGrid d (t + 5) := rfl
example (d t : ℕ) (input : GaussianDyadicInput d) :
    (gramCauchyDegreeOptimizedOutput d t input).precision =
      (gaussianOptimizedPrecisions (gramCauchyDegreeGrid d (t + 5)) (t + 5)
        (t + 5 + (d + 1).size + 2)).last + gramCauchyDegreeGrid d (t + 5) := rfl

-- The exposed numerator is literally read from this same fourth transform.
example (d t : ℕ) (input : GaussianDyadicArray d) (i : Fin (d + 1)) :
    let r := gramCauchyDegreeSourceRun d t input
    r.kernel.output.realNumerator i =
      (r.kernel.fourth.run.values[(Fin.ofNat (2 ^ gramCauchyDegreeGrid d (t + 5)) i.val).val]).1 := rfl
example (d t : ℕ) (input : GaussianDyadicArray d) :
    let r := gramCauchyDegreeSourceRun d t input
    r.charge = r.source.charge + r.kernel.fftCharge := rfl

-- Actual same-record residual and paid restricted sum, not two independent runs.
example (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gramCauchyDegreeGrid d s
    let A := k + s + (s + (d + 1).size + 2) + 16
    let r := gramCauchyDegreeSourceRun d t input
    r.source.charge + r.kernel.fftCharge ≤ (2 : ℕ) ^ 33 * (gaussianArrayPayload input ^ 2 + 2 ^ k * A ^ 3) ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input)))
        (generalFloorInput (gaussianDyadicDecode r.kernel.output)) z ≤ 1 / (2 : ℝ) ^ t) := by
  have h := gram_cauchy_degree_grid_source_charge d t input hd hP
  exact ⟨h.2.2.2.1, fun z hz => (h.2.2.1 z hz).1⟩
#print axioms gramCauchyDegreeGrid
#print axioms gramCauchyDegreeFiniteOutput
#print axioms gramCauchyDegreeOptimizedOutput
#print axioms gramCauchyDegreeSourceRun
end Qatlib.Tests.QSPGramCauchyDegreeGridRegression

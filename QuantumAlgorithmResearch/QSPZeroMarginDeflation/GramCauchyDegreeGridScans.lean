import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeGridFinite
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedScans
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! The same source/kernel run returns the certified optimized output. Only
source conversion and four FFT scans are charged, never the whole program. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

/-- R73/G430: actual same-output restricted scan certificate. -/
theorem gram_cauchy_degree_grid_source_charge :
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
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 3) := by
  intro d t input hd hP
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let r := gramCauchyDegreeSourceRun d t input
  let W := (d + 1) * (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 3
  have hsize := gram_cauchy_degree_grid_size d s
  have hfit : d + 1 ≤ 2 ^ k := by have h := hsize.2.1; change 2 * d < 2 ^ k at h; omega
  have hb := gaussian_optimized_source_kernel_charge d k s v input hfit hP
  have he : r.kernel.output = gramCauchyDegreeOptimizedOutput d t (gaussianArrayInput input) :=
    hb.1.trans (gaussian_optimized_resource_output_eq d k s v (gaussianArrayInput input))
  have hcorrect := gram_cauchy_degree_grid_optimized d t (gaussianArrayInput input) hd hP
  rw [← he] at hcorrect
  have hfee : r.charge ≤ (2 : ℕ) ^ 33 * (L ^ 2 + 2 ^ k * A ^ 3) := hb.2
  have hN : 2 ^ k ≤ (2 : ℕ) ^ 20 * ((d + 1) * (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2)) := by
    have hh := hsize.2.2.1
    change 2 ^ k ≤ _ at hh
    exact hh.trans_eq (by norm_num; ring)
  have hNterm : 2 ^ k * A ^ 3 ≤ (2 : ℕ) ^ 20 * W := by
    have hh := Nat.mul_le_mul_right (A ^ 3) hN
    exact hh.trans_eq (by dsimp only [W]; ring)
  have hpaid : r.charge ≤ (2 : ℕ) ^ 53 * (L ^ 2 + W) := by
    calc
      _ ≤ (2 : ℕ) ^ 33 * (L ^ 2 + 2 ^ k * A ^ 3) := hfee
      _ ≤ (2 : ℕ) ^ 33 * (L ^ 2 + (2 : ℕ) ^ 20 * W) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hNterm _)
      _ = (2 : ℕ) ^ 33 * L ^ 2 + (2 : ℕ) ^ 53 * W := by norm_num; ring
      _ ≤ (2 : ℕ) ^ 53 * L ^ 2 + (2 : ℕ) ^ 53 * W :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (by norm_num : (2 : ℕ) ^ 33 ≤ (2 : ℕ) ^ 53)) _
      _ = _ := by ring
  exact ⟨he, hcorrect.1, hcorrect.2.1, hfee, hpaid⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

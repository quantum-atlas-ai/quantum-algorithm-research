import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansPointLog
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansNonlinear
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansAlgebra
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansTable
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! All listed scan counters are bounded on the actual returned execution.
Observer/allocator/host/global-space scopes have not been silently added. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem retained_scan_budget (L N A a b c e f g : ℕ) (hA : 1 ≤ A)
    (ha : a ≤ (2 : ℕ) ^ 35 * (L ^ 2 + N * A ^ 3))
    (hb : b ≤ (2 : ℕ) ^ 40 * N * A ^ 3)
    (hc : c ≤ (2 : ℕ) ^ 94 * N * A ^ 5)
    (he : e ≤ (2 : ℕ) ^ 108 * N * A ^ 7)
    (hf : f ≤ (2 : ℕ) ^ 104 * N * A ^ 6)
    (hg : g ≤ (2 : ℕ) ^ 90 * N * A ^ 5) :
    a + b + c + e + f + g ≤ (2 : ℕ) ^ 112 * (L ^ 2 + N * A ^ 7) := by
  have h37 : A ^ 3 ≤ A ^ 7 := pow_le_pow_right₀ hA (by decide)
  have h57 : A ^ 5 ≤ A ^ 7 := pow_le_pow_right₀ hA (by decide)
  have h67 : A ^ 6 ≤ A ^ 7 := pow_le_pow_right₀ hA (by decide)
  have ha' := ha.trans (Nat.mul_le_mul_left ((2 : ℕ) ^ 35) (Nat.add_le_add_left (Nat.mul_le_mul_left N h37) (L ^ 2)))
  have hb' := hb.trans (Nat.mul_le_mul_left ((2 : ℕ) ^ 40 * N) h37)
  have hc' := hc.trans (Nat.mul_le_mul_left ((2 : ℕ) ^ 94 * N) h57)
  have hf' := hf.trans (Nat.mul_le_mul_left ((2 : ℕ) ^ 104 * N) h67)
  have hg' := hg.trans (Nat.mul_le_mul_left ((2 : ℕ) ^ 90 * N) h57)
  norm_num at ha' hb' hc' he hf' hg' ⊢
  nlinarith only [ha', hb', hc', he, hf', hg', Nat.zero_le (L ^ 2), Nat.zero_le (N * A ^ 7)]

private theorem retained_primary_bound (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gramCauchyDegreeGrid d s
    let v := s + (d + 1).size + 2
    (degreeRetainedScanRun d t input).retainedCharge ≤
      (2 : ℕ) ^ 112 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) := by
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let w := degreeRetainedScanRun d t input
  have hsel : w.selectedCharge ≤ (2 : ℕ) ^ 35 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * A ^ 3) := by
    rw [(degree_retained_scan_records d t input).2.1]
    exact (degree_exp_stage_selected_charge d t input hd hP).1
  have hpl := degree_retained_point_log_charge d t input hd hP
  have hsp := degree_retained_split_exp_charge d t input hd hP
  have hal := degree_retained_algebra_charge d t input hd hP
  have htb := degree_retained_table_charge d t input
  have hdecomp : w.retainedCharge = w.selectedCharge + w.pointControlCharge + w.logCharge +
      w.splitExpCharge + w.algebraCharge + w.tableCharge := rfl
  rw [hdecomp]
  exact retained_scan_budget (gaussianArrayPayload input) (2 ^ k) A
    w.selectedCharge w.pointControlCharge w.logCharge w.splitExpCharge w.algebraCharge w.tableCharge
    (by dsimp only [A]; omega) hsel hpl.1 hpl.2 hsp hal htb

private theorem retained_substitution (charge L N W A : ℕ)
    (hcharge : charge ≤ (2 : ℕ) ^ 112 * (L ^ 2 + N * A ^ 7))
    (hN : N ≤ (2 : ℕ) ^ 20 * W) :
    charge ≤ (2 : ℕ) ^ 132 * (L ^ 2 + W * A ^ 7) := by
  have hh := Nat.mul_le_mul_right (A ^ 7) hN
  have hB : L ^ 2 + N * A ^ 7 ≤ (2 : ℕ) ^ 20 * (L ^ 2 + W * A ^ 7) := by
    norm_num at hh ⊢
    nlinarith only [hh, Nat.zero_le (L ^ 2)]
  calc
    _ ≤ (2 : ℕ) ^ 112 * (L ^ 2 + N * A ^ 7) := hcharge
    _ ≤ (2 : ℕ) ^ 112 * ((2 : ℕ) ^ 20 * (L ^ 2 + W * A ^ 7)) := Nat.mul_le_mul_left _ hB
    _ = _ := by norm_num; ring

/-- R77/G453: complete listed-scan endpoint and the actual sealed array. -/
theorem degree_retained_scan_endpoint :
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
    a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2) := by
  intro d t input hd hP
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let W := (d + 1) * (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2)
  have hfee := retained_primary_bound d t input hd hP
  have hN : 2 ^ k ≤ (2 : ℕ) ^ 20 * W := by
    have hh := (gram_cauchy_degree_grid_size d s).2.2.1
    change 2 ^ k ≤ _ at hh
    exact hh.trans_eq (by dsimp only [W]; norm_num; ring)
  have hsub := retained_substitution (degreeRetainedScanRun d t input).retainedCharge L (2 ^ k) W A hfee hN
  have hout := degree_exp_stage_output d t input hd hP
  dsimp only
  exact ⟨hfee, hsub, hout.2.2.1, hout.2.2.2.1, hout.2.2.2.2⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

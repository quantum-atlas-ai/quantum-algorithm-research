import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpRetainedModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpLifetimeCertificate
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansResult
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! All listed counters are read from the actual new table execution. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped Matrix.Norms.L2Operator

theorem table_exp_retained_ledger (d t : ℕ) (input : GaussianDyadicArray d) :
    (tableExpRetainedRun d t input).ledger = degreeRetainedScanRun d t input := by
  dsimp only [tableExpRetainedRun, degreeRetainedScanRun]
  rw [table_exp_output_previous]

/-- G460: whole old ledger, without an independently executed old producer. -/
theorem table_exp_retained_records : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
    let w := tableExpRetainedRun d t input
    w.previous = gramCauchyDegreeTableExpRun d t input ∧
    w.ledger = degreeRetainedScanRun d t input ∧
    w.ledger.previous = w.previous.previous := by
  intro d t input
  exact ⟨rfl, table_exp_retained_ledger d t input, rfl⟩

theorem table_exp_retained_sum (d t : ℕ) (input : GaussianDyadicArray d) :
    (tableExpRetainedRun d t input).entries.sum = (tableExpRetainedRun d t input).ledger.retainedCharge := by
  dsimp only [tableExpRetainedRun, List.sum_cons, List.sum_nil]
  ring

private theorem member_le_sum (xs : List ℕ) (c : ℕ) (hc : c ∈ xs) : c ≤ xs.sum := by
  induction xs with
  | nil => simp at hc
  | cons x xs ih =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact Nat.le_add_right _ _
    · exact (ih hc).trans (Nat.le_add_left _ _)

/-- G461: exact length and sum, and no actual component disappears. -/
theorem table_exp_retained_coverage : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
    let w := tableExpRetainedRun d t input
    w.entries.length = 17 ∧
    w.entries.sum = w.ledger.retainedCharge ∧
    (∀ c ∈ w.entries, c ≤ w.ledger.retainedCharge) ∧
    w.ledger.selectedCharge ≤ w.ledger.retainedCharge := by
  intro d t input
  have hs := table_exp_retained_sum d t input
  refine ⟨rfl, hs, ?_, ?_⟩
  · intro c hc
    exact (member_le_sum _ c hc).trans_eq hs
  · let w := tableExpRetainedRun d t input
    have he : w.ledger.retainedCharge = w.ledger.selectedCharge + w.ledger.pointControlCharge +
        w.ledger.logCharge + w.ledger.splitExpCharge + w.ledger.algebraCharge + w.ledger.tableCharge := rfl
    change w.ledger.selectedCharge ≤ w.ledger.retainedCharge
    omega

/-- G462: the same new output, seventeen fees and distinct numerical scopes. -/
theorem table_exp_retained_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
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
    a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2) := by
  intro d t input hd hP
  have hf := degree_retained_scan_endpoint d t input hd hP
  have he := table_exp_retained_ledger d t input
  have hfirst := hf.1
  have hsecond := hf.2.1
  rw [← he] at hfirst hsecond
  rcases table_exp_degree_certificate d t input hd hP with
    ⟨_, htable, _, hsplit, hwindow, _, hdegree, hcircle, hbits⟩
  exact ⟨hfirst, hsecond, htable, hsplit, hwindow, hdegree, hcircle, hbits⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation

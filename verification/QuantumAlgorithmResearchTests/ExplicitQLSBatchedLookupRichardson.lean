module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BatchedLookupRichardson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
oq_verifies: explicit-qls-query-to-gate-gap

Strict consumers for repeated requests, the decoded phase bound, the slot moment,
and the relative-error contract for the actual perturbed iteration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open ExplicitQLS

namespace QuantumAlgorithmResearchTests.ExplicitQLSBatchedLookupRichardson

/-- An empty group between two occupied groups produces no result and preserves multiplicities. -/
theorem lookupConsumer (table : ℕ → Bool) (a b c n m : ℕ) :
    sweep table ([(a, n), (b, 0), (c, m)].flatMap fun (k, l) =>
      (k, true) :: List.replicate l (k, false)) none =
      List.replicate n (table a) ++ List.replicate m (table c) := by
  rw [sweep_blocks]
  simp

/-- The squared lower estimate is computed directly from the saturated folded count. -/
theorem phaseConsumer {M : ℕ} (y : Fin M) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθπ : θ ≤ Real.pi / 2)
    (hgood : |Real.pi / M * ((min y.val (M - y.val) : ℕ) : ℝ) - θ| ≤ Real.pi / M) :
    let out := Real.sin (Real.pi / M * ((min y.val (M - y.val) - 1 : ℕ) : ℝ)) ^ 2
    0 ≤ Real.sin θ ^ 2 - out ∧
      Real.sin θ ^ 2 - out ≤ 4 * Real.pi * Real.sqrt (Real.sin θ ^ 2) / M :=
  good_phase_probability y hθ0 hθπ hgood

/-- The moment bound holds on the squared slot products of a square matrix. -/
theorem momentConsumer (N D : ℕ) (A : Fin N → Fin N → ℝ) (v : Fin N → ℝ)
    (hcol : ∀ j, ∑ i, A i j ^ 2 ≤ 1) :
    (D : ℝ) * (∑ i, ∑ j, (A i j * v j) ^ 2) ≤ (D : ℝ) * ∑ j, v j ^ 2 :=
  slot_second_moment_le D A v hcol

/-- Two independently decoded good outcomes provide the two multiplication error budgets
for a full Richardson step on the scalar identity system. -/
theorem goodWindowRichardsonConsumer {M : ℕ} (ya yb : Fin M) (α β η ε : ℝ)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (haπ : α ≤ Real.pi / 2) (hbπ : β ≤ Real.pi / 2)
    (hwa : |foldedAngle ya - α| ≤ Real.pi / M) (hwb : |foldedAngle yb - β| ≤ Real.pi / M)
    (heta : 0 ≤ η) (hbudget : η ≤ ε / 16)
    (hδa : 4 * Real.pi * Real.sqrt (Real.sin α ^ 2) / M ≤ η)
    (hδb : 4 * Real.pi * Real.sqrt (Real.sin β ^ 2) / M ≤ η) :
    let direct := fun (_ : ℕ) (v : ℝ) => v + (Real.sin α ^ 2 - Real.sin (lowerAngle ya) ^ 2)
    let adjoint := fun (_ : ℕ) (v : ℝ) => v + (Real.sin β ^ 2 - Real.sin (lowerAngle yb) ^ 2)
    ‖richardsonIterate 1 direct adjoint 1 - (1 : ℝ)‖ ≤ ε := by
  let da := Real.sin α ^ 2 - Real.sin (lowerAngle ya) ^ 2
  let db := Real.sin β ^ 2 - Real.sin (lowerAngle yb) ^ 2
  obtain ⟨hda0, hda⟩ := good_phase_probability ya ha haπ hwa
  obtain ⟨hdb0, hdb⟩ := good_phase_probability yb hb hbπ hwb
  have hε : 0 ≤ ε := by linarith
  have hA (v : ℝ) : ‖v + da - v‖ ≤ η := by
    rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hda0]
    exact hda.trans hδa
  have hB (v : ℝ) : ‖v + db - v‖ ≤ η := by
    rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hdb0]
    exact hdb.trans hδb
  have h := richardson_relative_error (AddMonoidHom.id ℝ) (AddMonoidHom.id ℝ) 1 1 1
    rfl (fun _ => le_rfl) (fun _ => le_rfl) (fun _ v => v + da) (fun _ v => v + db) 1
    (c₀ := 1) (by norm_num) le_rfl heta (by simpa using hbudget)
    (by simp) (by simpa using heta) (by intro v; simp) (by simp)
    (by simpa using div_nonneg hε (by norm_num : (0 : ℝ) ≤ 4)) (fun _ _ => hA _) (fun _ _ => hB _)
  simpa only [norm_one, mul_one] using h

#print axioms ScanState
#print axioms sweep
#print axioms sweep_repeated
#print axioms sweep_blocks
#print axioms xorLookup
#print axioms xorLookup_involutive
#print axioms sweep_two_requests
#print axioms sweep_uninstalled
#print axioms ExplicitQLS.sum_mul_sq_le_sq_mul_sq
#print axioms second_moment_le
#print axioms foldedAngle
#print axioms lowerAngle
#print axioms lowerAngle_eq_max
#print axioms good_phase_angle
#print axioms good_phase_probability
#print axioms binned_phase_error_sq
#print axioms slot_second_moment_le
#print axioms richardson_error_le
#print axioms richardsonIterate
#print axioms richardson_relative_error
#print axioms lookupConsumer
#print axioms phaseConsumer
#print axioms momentConsumer
#print axioms goodWindowRichardsonConsumer

end QuantumAlgorithmResearchTests.ExplicitQLSBatchedLookupRichardson

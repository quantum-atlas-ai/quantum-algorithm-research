module

public import QuantumAlgorithmResearch.MultivarNorm.TailGradeData
public import Mathlib.Order.Lattice.Nat
/-! # Full response coefficients determine ordered orthogonal grades

The complete word recurrence moves each tail into the next tail. Orthogonal
differences of this descending flag therefore have strictly ordered zero blocks
for every letter. Response truncation terminates the flag, so all its grades,
including zero-dimensional ones, cover the original response span.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Longer coefficient tails are contained in shorter tails. -/
theorem response_tail_antitone (H : List J → E) : Antitone (responseTail H) := by
  intro s t hst
  apply Submodule.span_mono
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, hst.trans hw, rfl⟩

/-- Truncation of the response itself makes its degree tail zero. -/
theorem response_tail_zero (H : List J → E) (D : ℕ)
    (htruncate : ∀ w, D ≤ w.length → H w = 0) : responseTail H D = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply Submodule.span_le.mpr
  rintro x ⟨w, hw, rfl⟩
  exact (Submodule.mem_bot ℂ).mpr (htruncate w hw)

/-- The full recurrence advances every vector in the entire coefficient span,
rather than just advancing the listed generating coefficients. -/
theorem response_tail_shift (T : J → Module.End ℂ E) (H : List J → E)
    (hrec : ∀ j w, T j (H w) = H (j :: w)) (j : J) (s : ℕ) :
    (responseTail H s).map (T j) ≤ responseTail H (s + 1) := by
  unfold responseTail
  rw [Submodule.map_span_le]
  rintro x ⟨w, hw, rfl⟩
  rw [hrec j w]
  apply Submodule.subset_span
  refine ⟨j :: w, ?_, rfl⟩
  simpa only [List.length_cons] using Nat.succ_le_succ hw

/-- Distinct grades are orthogonal, independently of the response recurrence. -/
theorem response_grades_inner_zero (H : List J → E) (s t : ℕ) (hst : s ≠ t)
    (u v : E) (hu : u ∈ responseGrade H s) (hv : v ∈ responseGrade H t) :
    inner ℂ u v = 0 := by
  have hanti := response_tail_antitone H
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · have hv' : v ∈ responseTail H (s + 1) :=
      hanti (Nat.succ_le_of_lt hlt) hv.1
    exact Submodule.inner_left_of_mem_orthogonal hv' hu.2
  · have hu' : u ∈ responseTail H (t + 1) :=
      hanti (Nat.succ_le_of_lt hgt) hu.1
    exact Submodule.inner_right_of_mem_orthogonal hu' hv.2

/-- Every letter has zero blocks from a grade to the same or an earlier grade.
This conclusion follows from the full word recurrence and the tail flag. -/
theorem response_grade_letter_zero (T : J → Module.End ℂ E) (H : List J → E)
    (hrec : ∀ j w, T j (H w) = H (j :: w)) (j : J) (s t : ℕ) (hst : s ≤ t)
    (u v : E) (hu : u ∈ responseGrade H s) (hv : v ∈ responseGrade H t) :
    inner ℂ u (T j v) = 0 := by
  have hshift : T j v ∈ responseTail H (t + 1) :=
    response_tail_shift T H hrec j t (Submodule.mem_map_of_mem hv.1)
  have htail : T j v ∈ responseTail H (s + 1) :=
    response_tail_antitone H (Nat.succ_le_succ hst) hshift
  exact Submodule.inner_left_of_mem_orthogonal htail hu.2

section FiniteDimensional
variable [FiniteDimensional ℂ E]

/-- The next tail and its orthogonal grade decompose the current tail. -/
theorem response_grade_split (H : List J → E) (s : ℕ) :
    responseTail H (s + 1) ⊔ responseGrade H s = responseTail H s := by
  have hle : responseTail H (s + 1) ≤ responseTail H s :=
    response_tail_antitone H (Nat.le_succ s)
  simpa only [responseGrade, inf_comm] using
    Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle

private theorem response_grade_prefix (H : List J → E) (n : ℕ) :
    (⨆ s < n, responseGrade H s) ⊔ responseTail H n = responseTail H 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.iSup_lt_succ, sup_assoc,
        sup_comm (responseGrade H n) (responseTail H (n + 1)), response_grade_split]
      exact ih

/-- The D grades cover the full response span, including the empty D=0 case. -/
theorem response_tail_grade_cover (H : List J → E) (D : ℕ)
    (htruncate : ∀ w, D ≤ w.length → H w = 0) :
    responseTail H 0 = ⨆ s : Fin D, responseGrade H (s : ℕ) := by
  have hprefix := response_grade_prefix H D
  rw [response_tail_zero H D htruncate, sup_bot_eq] at hprefix
  have hindex : (⨆ s < D, responseGrade H s) =
      ⨆ s : Fin D, responseGrade H (s : ℕ) := by
    apply le_antisymm
    · refine iSup_le fun s => iSup_le fun hs => ?_
      exact le_iSup (fun t : Fin D => responseGrade H (t : ℕ)) ⟨s, hs⟩
    · refine iSup_le fun s => ?_
      exact le_iSup_of_le (s : ℕ) (le_iSup_of_le s.isLt le_rfl)
  exact hprefix.symm.trans hindex

/-- The complete polynomial response produces a terminated invariant tail flag,
all its orthogonal grades, and every ordered letter zero. None of the zero
blocks or the final grade coverage is assumed. -/
theorem response_tail_grades (T : J → Module.End ℂ E) (H : List J → E) (D : ℕ)
    (hrec : ∀ j w, T j (H w) = H (j :: w))
    (htruncate : ∀ w, D ≤ w.length → H w = 0) :
    Antitone (responseTail H) ∧
    responseTail H D = ⊥ ∧
    (∀ j s, (responseTail H s).map (T j) ≤ responseTail H (s + 1)) ∧
    (∀ s, responseTail H (s + 1) ⊔ responseGrade H s = responseTail H s) ∧
    (∀ (s t : Fin D), s ≠ t → ∀ u ∈ responseGrade H (s : ℕ),
      ∀ v ∈ responseGrade H (t : ℕ), inner ℂ u v = 0) ∧
    (∀ j (s t : Fin D), s ≤ t → ∀ u ∈ responseGrade H (s : ℕ),
      ∀ v ∈ responseGrade H (t : ℕ), inner ℂ u (T j v) = 0) ∧
    responseTail H 0 = ⨆ s : Fin D, responseGrade H (s : ℕ) := by
  refine ⟨response_tail_antitone H, response_tail_zero H D htruncate,
    response_tail_shift T H hrec, response_grade_split H, ?_, ?_,
    response_tail_grade_cover H D htruncate⟩
  · intro s t hst u hu v hv
    have hne : (s : ℕ) ≠ (t : ℕ) := fun h => hst (Fin.ext h)
    exact response_grades_inner_zero H s t hne u v hu hv
  · intro j s t hst u hu v hv
    exact response_grade_letter_zero T H hrec j s t hst u v hu hv

end FiniteDimensional
end QuantumAlgorithmResearch.MultivarNorm

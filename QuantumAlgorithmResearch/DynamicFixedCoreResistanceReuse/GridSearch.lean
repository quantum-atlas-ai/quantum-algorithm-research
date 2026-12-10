module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ShiftedBuckets
public import Mathlib.Data.List.FinRange

/-!

# Deterministic finite shift search
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

/-- Advance through the remaining shifts until a common bucket is found. Each visited
shift is recorded, including the successful one. -/
def scanShifts {J : Type} (sameBucket : J → Bool) : List J → Option J × List J
  | [] => (none, [])
  | j :: js =>
    if sameBucket j then (some j, [j]) else
      let (result, visited) := scanShifts sameBucket js
      (result, j :: visited)

/-- The greedy scan succeeds whenever the list contains a match, returns a matching shift,
and visits no shift twice unless it appears twice in the input list. -/
theorem scanShifts_spec {J : Type} (sameBucket : J → Bool) (js : List J) :
    (scanShifts sameBucket js).2 <+: js ∧
      (∀ j, (scanShifts sameBucket js).1 = some j → j ∈ js ∧ sameBucket j = true) ∧
      ((scanShifts sameBucket js).1 = none → ∀ j ∈ js, sameBucket j = false) := by
  induction js with
  | nil => simp [scanShifts]
  | cons j js ih =>
    by_cases hj : sameBucket j = true
    · simp only [scanShifts, hj, ↓reduceIte, Option.some.injEq, Option.some_ne_none, false_implies,
        and_true]
      exact ⟨⟨js, rfl⟩, fun _ hu => hu ▸ ⟨List.mem_cons_self .., hj⟩⟩
    · have hFalse : sameBucket j = false := Bool.eq_false_iff.mpr hj
      simp only [scanShifts, hFalse, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨remaining, hPrefix⟩ := ih.1
      refine ⟨⟨remaining, congrArg (List.cons j) hPrefix⟩, ?_, ?_⟩
      · intro u hu
        exact ⟨List.mem_cons_of_mem j (ih.2.1 u hu).1, (ih.2.1 u hu).2⟩
      · intro hn u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hFalse
        · exact ih.2.2 hn u hu

/-- Search the literal finite shift grid using equality of every padded integer coordinate. -/
def findCommonShift {V : Type} (m d : ℕ) (z : V → Fin d → ℤ) (s t : V) (a : ℤ) :
    Option (Fin m) × List (Fin m) :=
  scanShifts (fun j => decide (∀ i, shiftedBucket m a (z s i) j = shiftedBucket m a (z t i) j))
    (List.finRange m)

/-- Every sufficiently wide grid yields a successful deterministic search. The count uses
the actually visited shifts in the execution. -/
theorem findCommonShift_spec {V : Type} (m d : ℕ) (hm : 0 < m)
    (z : V → Fin d → ℤ) (s t : V) (a : ℤ) (ha : 0 < a) (hd : 8 * (d : ℝ) ≤ m)
    (hw : ∑ i, |(z s i : ℝ) - z t i| ≤ (a : ℝ) / 4) :
    ∃ j, (findCommonShift m d z s t a).1 = some j ∧
      (∀ i, shiftedBucket m a (z s i) j = shiftedBucket m a (z t i) j) ∧
      (findCommonShift m d z s t a).2.length ≤ m := by
  obtain ⟨j, hj⟩ := integer_grid_common_shift m hm z s t a ha (by simpa using hd) hw
  let sameBucket (j : Fin m) := decide (∀ i, shiftedBucket m a (z s i) j = shiftedBucket m a (z t i) j)
  have hTrue : sameBucket j = true := decide_eq_true hj
  obtain ⟨hp, hsome, hnone⟩ := scanShifts_spec sameBucket (List.finRange m)
  have hLength := hp.length_le
  rw [List.length_finRange] at hLength
  cases h : (scanShifts sameBucket (List.finRange m)).1 with
  | none =>
    have hf := hnone h j (List.mem_finRange j)
    rw [hTrue] at hf
    contradiction
  | some k =>
    exact ⟨k, h, of_decide_eq_true (hsome k h).2, hLength⟩

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

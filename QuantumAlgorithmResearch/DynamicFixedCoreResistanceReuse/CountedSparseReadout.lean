module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GroundedGraphEnergy
public import Init.Data.Vector.Lemmas
import Mathlib.Tactic.FieldSimp

/-!

# Addressed projection and energy reads on sparse cached rows
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

variable {k p q w : ℕ}

/-- A row of the leaf’s cross block has a terminal address, interior
address, and one stored conductance. -/
structure CrossWordRow (k p w : ℕ) where
  terminal : Fin k
  interior : Fin p
  conductance : BitVec w

/-- One address update to a real terminal projection. -/
def applyCrossWord (voltages : Vector (BitVec q) p) (row : CrossWordRow k p w) (prior : Vector ℤ k) :
    Vector ℤ k :=
  let coordinate := (row.conductance.toNat : ℤ) * voltages[row.interior].toInt
  prior.set row.terminal (prior[row.terminal] + coordinate)

/-- Scatter the cross weights into the terminal projection. On each
nonempty row the loop reads three edge fields, one potential, one prior
terminal cell, and writes that cell. -/
def executeCrossProjection (voltages : Vector (BitVec q) p) : List (CrossWordRow k p w) →
    Vector ℤ k → Vector ℤ k × ℕ
  | [], prior => (prior, 0)
  | row :: rows, prior =>
    let next := applyCrossWord voltages row prior
    let (out, accesses) := executeCrossProjection voltages rows next
    (out, accesses + 6)

/-- The indexed write implements the cross contribution at exactly one
terminal address. -/
theorem applyCrossWord_get (voltages : Vector (BitVec q) p) (row : CrossWordRow k p w)
    (prior : Vector ℤ k) (j : Fin k) :
    (applyCrossWord voltages row prior)[j.val] = prior[j.val] +
      if j = row.terminal then (row.conductance.toNat : ℤ) * voltages[row.interior].toInt else 0 := by
  by_cases h : j = row.terminal
  · subst j
    simp [applyCrossWord]
  · have hIndex : row.terminal.val ≠ j.val := fun e => h (Fin.ext e.symm)
    simp [applyCrossWord, h, hIndex]

/-- The executed scatter gives the corresponding sum over the sparse
cross block and charges each accessed cell. -/
theorem executeCrossProjection_refines (voltages : Vector (BitVec q) p)
    (rows : List (CrossWordRow k p w)) (prior : Vector ℤ k) :
    (∀ j : Fin k, (executeCrossProjection voltages rows prior).1[j.val] = prior[j.val] +
      (rows.map fun row => if j = row.terminal then (row.conductance.toNat : ℤ) *
        voltages[row.interior].toInt else 0).sum) ∧
      (executeCrossProjection voltages rows prior).2 = 6 * rows.length := by
  induction rows generalizing prior with
  | nil => simp [executeCrossProjection]
  | cons row rows ih =>
    obtain ⟨hVal, hCost⟩ := ih (applyCrossWord voltages row prior)
    constructor
    · intro j
      simp only [executeCrossProjection, hVal, applyCrossWord_get, List.map_cons, List.sum_cons, add_assoc]
    · simp only [executeCrossProjection, hCost, List.length_cons, Nat.mul_succ]

/-- The signed scatter uses one common demand scale, the product of
the conductance and potential decoding denominators. -/
theorem executeCrossProjection_decoded (voltages : Vector (BitVec q) p)
    (rows : List (CrossWordRow k p w)) (prior : Vector ℤ k)
    (j : Fin k) (conductanceScale potentialScale : ℝ) :
    ((executeCrossProjection voltages rows prior).1[j.val] : ℝ) /
        (conductanceScale * potentialScale) =
      (prior[j.val] : ℝ) / (conductanceScale * potentialScale) +
        (rows.map fun row => if j = row.terminal then
          ((row.conductance.toNat : ℝ) / conductanceScale) *
            ((voltages[row.interior].toInt : ℝ) / potentialScale) else 0).sum := by
  induction rows generalizing prior with
  | nil => simp [executeCrossProjection]
  | cons row rows ih =>
    rw [executeCrossProjection, ih, applyCrossWord_get]
    simp only [Int.cast_add, add_div, List.map_cons, List.sum_cons, add_assoc]
    by_cases hit : j = row.terminal
    · simp only [ite_eq_left hit, Int.cast_mul, Int.cast_natCast, div_mul_div_comm]
    · simp only [ite_eq_right hit, Int.cast_zero, zero_div, zero_add]

/-- Execute a squared voltage-drop sum on stored nonnegative conductances.
Each edge reads its three fields and both potentials. -/
def executeEdgeEnergy (voltages : Vector (BitVec q) k) :
    List (ConductanceEdge (Fin k) w) → ℤ × ℕ
  | [] => (0, 0)
  | row :: rows =>
    let drop := voltages[row.source].toInt - voltages[row.target].toInt
    let contribution := (row.word.toNat : ℤ) * (drop * drop)
    let (remaining, accesses) := executeEdgeEnergy voltages rows
    (contribution + remaining, accesses + 5)

/-- Every executed integer energy agrees with the real energy of the
decoded voltage words. The number of row and potential reads is exact. -/
theorem executeEdgeEnergy_refines (voltages : Vector (BitVec q) k)
    (rows : List (ConductanceEdge (Fin k) w)) :
    ((executeEdgeEnergy voltages rows).1 : ℝ) =
      (rows.map fun row => row.weight *
        ((voltages[row.source].toInt : ℝ) - (voltages[row.target].toInt : ℝ)) ^ 2).sum ∧
      (executeEdgeEnergy voltages rows).2 = 5 * rows.length := by
  induction rows with
  | nil => simp [executeEdgeEnergy]
  | cons row rows ih =>
    simp only [executeEdgeEnergy, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, ih.1, ih.2,
      List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, ConductanceEdge.weight, pow_two,
      and_self]

/-- The same fixed-point readout with the common potential scale removed. -/
theorem executeEdgeEnergy_scaled (voltages : Vector (BitVec q) k)
    (rows : List (ConductanceEdge (Fin k) w)) (scale : ℕ) :
    ((executeEdgeEnergy voltages rows).1 : ℝ) / (scale : ℝ) ^ 2 =
      (rows.map fun row => row.weight *
        (((voltages[row.source].toInt : ℝ) / scale) - ((voltages[row.target].toInt : ℝ) / scale)) ^ 2).sum := by
  rw [(executeEdgeEnergy_refines voltages rows).1]
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.sum_cons, add_div, ih, ← sub_div, div_pow]
    rw [mul_div_assoc]

/-- Decode the squared-drop sum using independent conductance and
potential scales. The result has the same units as the embedding term. -/
theorem executeEdgeEnergy_decoded (voltages : Vector (BitVec q) k)
    (rows : List (ConductanceEdge (Fin k) w)) (conductanceScale : ℝ) (potentialScale : ℕ) :
    ((executeEdgeEnergy voltages rows).1 : ℝ) /
        (conductanceScale * (potentialScale : ℝ) ^ 2) =
      (rows.map fun row => (row.weight / conductanceScale) *
        (((voltages[row.source].toInt : ℝ) / potentialScale) -
          ((voltages[row.target].toInt : ℝ) / potentialScale)) ^ 2).sum := by
  rw [mul_comm conductanceScale, ← div_div, executeEdgeEnergy_scaled]
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.sum_cons, add_div, ih, div_mul_eq_mul_div]

/-- Read the two cross blocks and two terminal edge tables for one
query. The active rows stay in their own table, so there is no append pass
before calculating their energy. -/
def executeSparseReadout
    (leftVoltages : Vector (BitVec q) p) (rightVoltages : Vector (BitVec q) p)
    (leftCross rightCross : List (CrossWordRow k p w)) (initialProjection : Vector ℤ k)
    (finalVoltages : Vector (BitVec q) k)
    (retained active : List (ConductanceEdge (Fin k) w)) (shortedNumerator : ℤ) :
    (Vector ℤ k × ℤ) × ℕ :=
  let (left, c₁) := executeCrossProjection leftVoltages leftCross initialProjection
  let (both, c₂) := executeCrossProjection rightVoltages rightCross left
  let (coreEnergy, c₃) := executeEdgeEnergy finalVoltages retained
  let (activeEnergy, c₄) := executeEdgeEnergy finalVoltages active
  ((both, shortedNumerator + coreEnergy + activeEnergy), c₁ + c₂ + c₃ + c₄)

/-- The projection, energy result, and access total come from one
execution. The bound applies uniformly to every admitted table and set
of actual voltage words. -/
theorem executeSparseReadout_spec
    (leftVoltages rightVoltages : Vector (BitVec q) p)
    (leftCross rightCross : List (CrossWordRow k p w)) (initialProjection : Vector ℤ k)
    (finalVoltages : Vector (BitVec q) k)
    (retained active : List (ConductanceEdge (Fin k) w)) (shortedNumerator : ℤ) :
    let r := executeSparseReadout leftVoltages rightVoltages leftCross rightCross
      initialProjection finalVoltages retained active shortedNumerator
    (∀ j : Fin k, r.1.1[j.val] = initialProjection[j.val] +
      (leftCross.map fun row => if j = row.terminal then (row.conductance.toNat : ℤ) *
        leftVoltages[row.interior].toInt else 0).sum +
      (rightCross.map fun row => if j = row.terminal then (row.conductance.toNat : ℤ) *
        rightVoltages[row.interior].toInt else 0).sum) ∧
      (r.1.2 : ℝ) = (shortedNumerator : ℝ) +
        (retained.map fun row => row.weight *
          ((finalVoltages[row.source].toInt : ℝ) - (finalVoltages[row.target].toInt : ℝ)) ^ 2).sum +
        (active.map fun row => row.weight *
          ((finalVoltages[row.source].toInt : ℝ) - (finalVoltages[row.target].toInt : ℝ)) ^ 2).sum ∧
      r.2 = 6 * (leftCross.length + rightCross.length) + 5 * (retained.length + active.length) := by
  let left := (executeCrossProjection leftVoltages leftCross initialProjection).1
  obtain ⟨hLeft, hLeftCount⟩ := executeCrossProjection_refines leftVoltages leftCross initialProjection
  obtain ⟨hRight, hRightCount⟩ := executeCrossProjection_refines rightVoltages rightCross left
  obtain ⟨hRetained, hRetainedCount⟩ := executeEdgeEnergy_refines finalVoltages retained
  obtain ⟨hActive, hActiveCount⟩ := executeEdgeEnergy_refines finalVoltages active
  constructor
  · intro j
    change (executeCrossProjection rightVoltages rightCross left).1[j.val] = _
    rw [hRight j, hLeft j]
  · constructor
    · simp only [executeSparseReadout, Int.cast_add, hRetained, hActive]
    · change (executeCrossProjection leftVoltages leftCross initialProjection).2 +
        (executeCrossProjection rightVoltages rightCross left).2 +
        (executeEdgeEnergy finalVoltages retained).2 + (executeEdgeEnergy finalVoltages active).2 = _
      rw [hLeftCount, hRightCount, hRetainedCount, hActiveCount]
      omega

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

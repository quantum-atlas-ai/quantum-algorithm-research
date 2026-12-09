import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGivensData
import Mathlib.Data.List.FinRange
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

/-!
Finite exact-array input for the adjacent-Majorana half-packet producer.
Every tail is computed from the ORIGINAL rational array, not from an updated
approximate vector. Reduced rational numerator/denominator data and signs are
computed here; no mass certificate, real root, angle, or matrix is an input.

The descending list has size d-1, including zero-tail identity descriptors.
For d=2*n its pivot order is exactly the interleaved a_0,b_0,a_1,b_1,... order
used by the native X/ZZ pair words. This file does not emit those words or prove
elimination/observable error. The direct finite sums used here may rescan the
array for each pivot; no linear-time or complete bit-cost theorem is asserted.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailData

open scoped BigOperators

/-- Total finite array lookup; out-of-range coordinates are zero. -/
def coefficient (v : Array ℚ) (j : ℕ) : ℚ := (v[j]?).getD 0

theorem coefficient_eq_getElem (v : Array ℚ) (j : ℕ) (hj : j < v.size) :
    coefficient v j = v[j] := by
  simp only [coefficient, Array.getElem?_eq_getElem hj, Option.getD_some]

theorem coefficient_outside (v : Array ℚ) (j : ℕ) (hj : v.size ≤ j) :
    coefficient v j = 0 := by
  simp only [coefficient, Array.getElem?_eq_none hj, Option.getD_none]

/-- Literal original tail sum, including the pivot square. -/
def tailMass (v : Array ℚ) (j : ℕ) : ℚ :=
  ∑ k : Fin v.size, if j ≤ k.val then (coefficient v k.val)^2 else 0

theorem tailMass_nonneg (v : Array ℚ) (j : ℕ) : 0 ≤ tailMass v j := by
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem coefficient_sq_le_tail (v : Array ℚ) (j : ℕ) (i : Fin v.size)
    (hji : j ≤ i.val) : (coefficient v i.val)^2 ≤ tailMass v j := by
  have hs := Finset.single_le_sum
    (f := fun k : Fin v.size => if j ≤ k.val then (coefficient v k.val)^2 else 0)
    (fun k _ => by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl)
    (Finset.mem_univ i)
  simpa only [tailMass, if_pos hji] using hs

theorem coefficient_eq_zero_of_tail_zero (v : Array ℚ) (j : ℕ)
    (ht : tailMass v j = 0) (i : Fin v.size) (hji : j ≤ i.val) :
    coefficient v i.val = 0 := by
  have hle : (coefficient v i.val)^2 ≤ 0 := by
    simpa only [ht] using coefficient_sq_le_tail v j i hji
  exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

/-- No division by an approximate or caller-supplied tail mass. -/
def probability (v : Array ℚ) (j : ℕ) : ℚ :=
  (coefficient v j)^2 / tailMass v j

def numerator (v : Array ℚ) (j : ℕ) : ℕ := (probability v j).num.toNat
def denominator (v : Array ℚ) (j : ℕ) : ℕ := (probability v j).den

theorem probability_nonneg (v : Array ℚ) (j : ℕ) : 0 ≤ probability v j :=
  div_nonneg (sq_nonneg _) (tailMass_nonneg v j)

theorem denominator_pos (v : Array ℚ) (j : ℕ) : 0 < denominator v j :=
  (probability v j).den_pos

theorem zero_tail_fraction (v : Array ℚ) (j : ℕ) (ht : tailMass v j = 0) :
    numerator v j = 0 ∧ denominator v j = 1 := by
  simp [numerator, denominator, probability, ht]

/-- Exact extraction of the actual reduced rational probability. -/
theorem probability_ratio (v : Array ℚ) (j : ℕ) :
    (numerator v j : ℚ) / (denominator v j : ℚ) =
      (coefficient v j)^2 / tailMass v j := by
  have hn : 0 ≤ (probability v j).num := Rat.num_nonneg.mpr (probability_nonneg v j)
  have hi : ((probability v j).num.toNat : ℤ) = (probability v j).num :=
    Int.toNat_of_nonneg hn
  have hq : ((probability v j).num.toNat : ℚ) = ((probability v j).num : ℚ) := by
    exact_mod_cast hi
  change ((probability v j).num.toNat : ℚ) / (probability v j).den = probability v j
  rw [hq]
  exact (probability v j).num_div_den

theorem probability_ratio_real (v : Array ℚ) (j : ℕ) :
    (numerator v j : ℝ) / (denominator v j : ℝ) =
      (coefficient v j : ℝ)^2 / (tailMass v j : ℝ) := by
  have he := congrArg (fun q : ℚ => (q : ℝ)) (probability_ratio v j)
  push_cast at he
  exact he

theorem probability_le_one (v : Array ℚ) (j : Fin v.size) :
    probability v j.val ≤ 1 := by
  by_cases ht : tailMass v j.val = 0
  · simp only [probability, ht, div_zero]
    norm_num
  · have hp : 0 < tailMass v j.val :=
      lt_of_le_of_ne (tailMass_nonneg v j.val) (Ne.symm ht)
    exact (div_le_one hp).mpr (coefficient_sq_le_tail v j.val j le_rfl)

theorem numerator_le_denominator (v : Array ℚ) (j : Fin v.size) :
    numerator v j.val ≤ denominator v j.val := by
  have hp := probability_le_one v j
  change (coefficient v j.val)^2 / tailMass v j.val ≤ 1 at hp
  rw [← probability_ratio v j.val] at hp
  have hd : (0 : ℚ) < (denominator v j.val : ℚ) := by
    exact_mod_cast denominator_pos v j.val
  have hn := (div_le_one hd).mp hp
  exact_mod_cast hn

def negativeCos (v : Array ℚ) (j : ℕ) : Bool := decide (coefficient v j < 0)

/-- Only the first executed (rightmost) elimination reads the last sine sign. -/
def negativeSin (v : Array ℚ) (j : ℕ) : Bool :=
  decide (j + 2 = v.size ∧ coefficient v (v.size - 1) < 0)

@[simp] theorem negativeCos_eq_true (v : Array ℚ) (j : ℕ) :
    negativeCos v j = true ↔ coefficient v j < 0 := by simp [negativeCos]

@[simp] theorem negativeSin_eq_true (v : Array ℚ) (j : ℕ) :
    negativeSin v j = true ↔ j + 2 = v.size ∧ coefficient v (v.size - 1) < 0 := by
  simp [negativeSin]

theorem negativeSin_eq_false_of_not_last (v : Array ℚ) (j : ℕ)
    (hj : j + 2 ≠ v.size) : negativeSin v j = false := by simp [negativeSin, hj]

/-- Zero tail is EXACT identity, rather than an approximation to a 0/0 node. -/
def halfData (v : Array ℚ) (j b : ℕ) : GaussianRat :=
  if tailMass v j = 0 then (1, 0)
  else BoundaryMajoranaGivensData.signedHalfData (numerator v j) (denominator v j) b
    (negativeCos v j) (negativeSin v j)

theorem halfData_zero_tail (v : Array ℚ) (j b : ℕ) (ht : tailMass v j = 0) :
    halfData v j b = (1, 0) := if_pos ht

theorem halfData_positive_tail (v : Array ℚ) (j b : ℕ) (ht : 0 < tailMass v j) :
    halfData v j b =
      BoundaryMajoranaGivensData.signedHalfData (numerator v j) (denominator v j) b
        (negativeCos v j) (negativeSin v j) := if_neg (ne_of_gt ht)

theorem halfData_circle (v : Array ℚ) (j b : ℕ) :
    (halfData v j b).1^2 + (halfData v j b).2^2 = 1 := by
  by_cases ht : tailMass v j = 0
  · rw [halfData_zero_tail v j b ht]
    norm_num
  · simpa only [halfData, if_neg ht] using
      BoundaryMajoranaGivensData.signedHalfData_circle
        (numerator v j) (denominator v j) b (negativeCos v j) (negativeSin v j)

/-- Materialized finite packet fields; all are generated from the same array. -/
structure Step (d : ℕ) where
  pivot : Fin (d - 1)
  A : ℕ
  D : ℕ
  negCos : Bool
  negSin : Bool
  data : GaussianRat

def step (v : Array ℚ) (b : ℕ) (j : Fin (v.size - 1)) : Step v.size where
  pivot := j
  A := numerator v j.val
  D := denominator v j.val
  negCos := negativeCos v j.val
  negSin := negativeSin v j.val
  data := halfData v j.val b

theorem step_domain (v : Array ℚ) (b : ℕ) (j : Fin (v.size - 1)) :
    0 < (step v b j).D ∧ (step v b j).A ≤ (step v b j).D := by
  refine ⟨denominator_pos v j.val, ?_⟩
  exact numerator_le_denominator v ⟨j.val, by have := j.isLt; omega⟩

theorem step_ratio (v : Array ℚ) (b : ℕ) (j : Fin (v.size - 1)) :
    ((step v b j).A : ℚ) / ((step v b j).D : ℚ) =
      (coefficient v j.val)^2 / tailMass v j.val := probability_ratio v j.val

theorem step_circle (v : Array ℚ) (b : ℕ) (j : Fin (v.size - 1)) :
    (step v b j).data.1^2 + (step v b j).data.2^2 = 1 :=
  halfData_circle v j.val b

/-- Chronological descending elimination; no 2^d enumeration. -/
def produce (v : Array ℚ) (b : ℕ) : List (Step v.size) :=
  (List.finRange (v.size - 1)).reverse.map (step v b)

theorem produce_length (v : Array ℚ) (b : ℕ) : (produce v b).length = v.size - 1 := by
  simp [produce]

theorem produce_circle (v : Array ℚ) (b : ℕ) (p : Step v.size)
    (hp : p ∈ produce v b) : p.data.1^2 + p.data.2^2 = 1 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact step_circle v b j

theorem produce_domain (v : Array ℚ) (b : ℕ) (p : Step v.size)
    (hp : p ∈ produce v b) : 0 < p.D ∧ p.A ≤ p.D := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact step_domain v b j

theorem produce_ratio (v : Array ℚ) (b : ℕ) (p : Step v.size)
    (hp : p ∈ produce v b) :
    (p.A : ℚ) / (p.D : ℚ) =
      (coefficient v p.pivot.val)^2 / tailMass v p.pivot.val := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact step_ratio v b j

theorem produce_signs (v : Array ℚ) (b : ℕ) (p : Step v.size)
    (hp : p ∈ produce v b) :
    (p.negCos = true ↔ coefficient v p.pivot.val < 0) ∧
    (p.negSin = true ↔ p.pivot.val + 2 = v.size ∧ coefficient v (v.size - 1) < 0) := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨negativeCos_eq_true v j.val, negativeSin_eq_true v j.val⟩

theorem produce_small (v : Array ℚ) (b : ℕ) (hv : v.size ≤ 1) : produce v b = [] := by
  have hs : v.size - 1 = 0 := by omega
  simp [produce, hs]

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailData

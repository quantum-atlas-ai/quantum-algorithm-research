module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GroundedResistance
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact integer shifts of resistance buckets

-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

/-- A shifted bucket key uses exact integer numerator and denominator arithmetic, including
negative embedding coordinates. -/
def shiftedBucket (m : ℕ) (a x : ℤ) (j : Fin m) : ℤ :=
  ((m : ℤ) * x + (j.val : ℤ) * a) / ((m : ℤ) * a)

/-- Each separating shift for ordered coordinates picks a distinct integer boundary in the
scaled half-open interval. -/
theorem ordered_bad_shift_count (m : ℕ) (hm : 0 < m) (a x y : ℤ)
    (ha : 0 < a) (hxy : x ≤ y) :
    ((univ : Finset (Fin m)).filter (fun j => shiftedBucket m a x j ≠ shiftedBucket m a y j)).card ≤
      (Finset.Ioc ((m : ℤ) * x / a) ((m : ℤ) * y / a)).card := by
  let bad := (univ : Finset (Fin m)).filter (fun j => shiftedBucket m a x j ≠ shiftedBucket m a y j)
  let f (j : Fin m) : ℤ := (m : ℤ) * (shiftedBucket m a x j + 1) - j.val
  have hM : 0 < (m : ℤ) := by exact_mod_cast hm
  have hd : 0 < (m : ℤ) * a := mul_pos hM ha
  change bad.card ≤ _
  apply card_le_card_of_injOn f
  · intro j hj
    have hh : shiftedBucket m a x j ≤ shiftedBucket m a y j := by
      unfold shiftedBucket
      exact Int.ediv_le_ediv hd (by gcongr)
    have hneq : shiftedBucket m a x j ≠ shiftedBucket m a y j := (mem_filter.mp hj).2
    have hRight := (Int.le_ediv_iff_mul_le hd).mp (show shiftedBucket m a x j + 1 ≤
      shiftedBucket m a y j by omega)
    have hLeft := (Int.ediv_lt_iff_lt_mul hd).mp (show
      ((m : ℤ) * x + (j.val : ℤ) * a) / ((m : ℤ) * a) < shiftedBucket m a x j + 1 by
      change shiftedBucket m a x j < shiftedBucket m a x j + 1
      omega)
    apply mem_Ioc.mpr
    constructor
    · apply (Int.ediv_lt_iff_lt_mul ha).mpr
      dsimp [f]
      linarith only [hLeft]
    · apply (Int.le_ediv_iff_mul_le ha).mpr
      dsimp [f]
      change (shiftedBucket m a x j + 1) * ((m : ℤ) * a) ≤
        (m : ℤ) * y + (j.val : ℤ) * a at hRight
      linarith only [hRight]
  · intro i _ j _ hij
    have hf (k : Fin m) : (-f k) % (m : ℤ) = k.val := by
      have hId : -f k = (k.val : ℤ) + (m : ℤ) * (-(shiftedBucket m a x k + 1)) := by
        dsimp [f]
        ring
      rw [hId, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity)]
      exact_mod_cast k.isLt
    have h := congrArg (fun z : ℤ => (-z) % (m : ℤ)) hij
    rw [hf, hf] at h
    exact Fin.ext (by exact_mod_cast h)

/-- The exact number of separating shifts is bounded by the scaled coordinate distance
plus one. -/
theorem bad_shift_count (m : ℕ) (hm : 0 < m) (a x y : ℤ) (ha : 0 < a) :
    (((univ : Finset (Fin m)).filter
      (fun j => shiftedBucket m a x j ≠ shiftedBucket m a y j)).card : ℝ) ≤
        (m : ℝ) * |(x : ℝ) - y| / (a : ℝ) + 1 := by
  suffices h : ∀ x y : ℤ, x ≤ y →
      (((univ : Finset (Fin m)).filter
        (fun j => shiftedBucket m a x j ≠ shiftedBucket m a y j)).card : ℝ) ≤
        (m : ℝ) * |(x : ℝ) - y| / (a : ℝ) + 1 by
    rcases le_total x y with hxy | hyx
    · exact h x y hxy
    · simpa only [ne_comm, abs_sub_comm] using h y x hyx
  intro x y hxy
  let l := ((m : ℤ) * x) / a
  let u := ((m : ℤ) * y) / a
  have hlu : l ≤ u := Int.ediv_le_ediv ha (by gcongr)
  have hl := (Int.ediv_lt_iff_lt_mul ha).mp (show ((m : ℤ) * x) / a < l + 1 by
    change l < l + 1
    omega)
  have hu := Int.ediv_mul_le ((m : ℤ) * y) ha.ne'
  change u * a ≤ (m : ℤ) * y at hu
  have hCard := Int.card_Ioc_of_le l u hlu
  have hCardR : ((Finset.Ioc l u).card : ℝ) = (u : ℝ) - l := by exact_mod_cast hCard
  have hh : ((u : ℝ) - l) * (a : ℝ) ≤ (m : ℝ) * ((y : ℝ) - x) + a := by
    have h₁ : (m : ℝ) * (x : ℝ) < ((l : ℝ) + 1) * (a : ℝ) := by exact_mod_cast hl
    have h₂ : (u : ℝ) * (a : ℝ) ≤ (m : ℝ) * (y : ℝ) := by exact_mod_cast hu
    linarith only [h₁, h₂]
  refine (show (((univ : Finset (Fin m)).filter
    (fun j => shiftedBucket m a x j ≠ shiftedBucket m a y j)).card : ℝ) ≤ ((Finset.Ioc l u).card : ℝ)
    by exact_mod_cast ordered_bad_shift_count m hm a x y ha hxy).trans ?_
  rw [hCardR, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hxy))]
  apply (le_div_iff₀ (show (0 : ℝ) < a by exact_mod_cast ha)).mpr at hh
  convert hh using 1
  have hn : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

/-- The integer grid search always finds a shift shared by the two embedded endpoints. -/
theorem integer_grid_common_shift {I V : Type} [Fintype I]
    (m : ℕ) (hm : 0 < m) (z : V → I → ℤ) (s t : V) (a : ℤ) (ha : 0 < a)
    (hDims : 8 * (Fintype.card I : ℝ) ≤ m)
    (hwidth : ∑ i, |(z s i : ℝ) - z t i| ≤ (a : ℝ) / 4) :
    ∃ j : Fin m, ∀ i, shiftedBucket m a (z s i) j = shiftedBucket m a (z t i) j := by
  have hNonempty : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  obtain ⟨j, _, hj⟩ := common_shift_of_axis_counts (univ : Finset I) (univ : Finset (Fin m))
    (fun k v i => shiftedBucket m a (z v i) k) s t (a : ℝ) (fun i => |(z s i : ℝ) - z t i|)
    (by exact_mod_cast ha) hNonempty (by simpa using hDims) hwidth
    (fun i _ => by
      have hh := bad_shift_count m hm a (z s i) (z t i) ha
      simp only [card_univ, Fintype.card_fin]
      linarith only [hh])
  exact ⟨j, fun i => hj i (mem_univ _)⟩

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

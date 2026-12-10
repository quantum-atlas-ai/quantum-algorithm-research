module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochStackFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Even value and odd flux on the periodic cell
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- Reflection fixes the value coordinate and negates the flux coordinate. -/
@[expose] public noncomputable def fluxReflection : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Mirror the value evenly and the flux oddly across the origin. -/
@[expose] public noncomputable def reflectedState (u : ℝ → ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  if 0 ≤ x then u x else fluxReflection (u (-x))

/-- The reflected velocity acquires the additional sign from differentiating
the reflected coordinate. -/
@[expose] public noncomputable def reflectedRate (f : ℝ → ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  if 0 ≤ x then f x else -fluxReflection (f (-x))

/-- A state with zero flux is fixed by reflection. -/
public theorem fluxReflection_fixed {x : ℝ × ℝ} (h : x.2 = 0) :
    fluxReflection x = x := by
  apply Prod.ext <;> simp [fluxReflection, h]

/-- Reflecting a half-period primitive with zero endpoint flux gives a
periodic primitive on the full period. -/
public theorem reflectedPrimitive {b : ℝ} {u f : ℝ → ℝ × ℝ} (hb : 0 < b)
    (hu : ∀ x ∈ Icc (0 : ℝ) b, (∫ t in (0 : ℝ)..x, f t) = u x - u 0)
    (hf : IntervalIntegrable f volume 0 b) (hzero : (u 0).2 = 0) (hend : (u b).2 = 0)
    {x : ℝ} (hx : x ∈ Icc (-b) b) :
    IntervalIntegrable (reflectedRate f) volume (-b) x ∧
      (∫ t in -b..x, reflectedRate f t) = reflectedState u x - reflectedState u (-b) := by
  have hab (y : ℝ) (hy : y ∈ Icc (0 : ℝ) b) : IntervalIntegrable f volume 0 y :=
    hf.mono_set (by rw [uIcc_of_le hy.1, uIcc_of_le hb.le]; exact Icc_subset_Icc_right hy.2)
  have hneg (y : ℝ) (hy : y ∈ Icc (-b) 0) :
      IntervalIntegrable (reflectedRate f) volume (-b) y ∧
        (∫ t in -b..y, reflectedRate f t) = fluxReflection (u (-y) - u b) := by
    have hy' : -y ∈ Icc (0 : ℝ) b := ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
    have hsub : IntervalIntegrable f volume (-y) b :=
      (hab _ hy').symm.trans hf
    have hcomp : IntervalIntegrable (fun t => f (-t)) volume (-b) y := by
      simpa using (IntervalIntegrable.iff_comp_neg (f := f) (a := b) (b := -y) (by finiteness)).mp hsub.symm
    have hL : IntervalIntegrable (fun t => fluxReflection (f (-t))) volume (-b) y :=
      ⟨fluxReflection.integrable_comp hcomp.1, fluxReflection.integrable_comp hcomp.2⟩
    have hí := hL.neg
    have he : EqOn (fun t => -fluxReflection (f (-t))) (reflectedRate f) (uIoo (-b) y) := by
      intro t ht
      rw [uIoo_of_le hy.1] at ht
      rw [reflectedRate, ite_eq_right (not_le_of_gt (ht.2.trans_le hy.2))]
    refine ⟨hí.congr_uIoo he, ?_⟩
    rw [intervalIntegral.integral_congr_uIoo he.symm, intervalIntegral.integral_neg,
      fluxReflection.intervalIntegral_comp_comm hcomp, intervalIntegral.integral_comp_neg, neg_neg,
      ← intervalIntegral.integral_interval_sub_left hf (hab _ hy'), hu _ ⟨hb.le, le_rfl⟩, hu _ hy']
    rw [← map_neg]
    abel_nf
  have hbneg : ¬0 ≤ -b := by linarith
  rw [show reflectedState u (-b) = u b by
    rw [reflectedState, ite_eq_right hbneg, neg_neg, fluxReflection_fixed hend]]
  by_cases hpos : 0 ≤ x
  · have hx' : x ∈ Icc (0 : ℝ) b := ⟨hpos,hx.2⟩
    obtain ⟨hi, hval⟩ := hneg 0 ⟨by linarith, le_rfl⟩
    have he : EqOn f (reflectedRate f) (uIoc 0 x) := by
      intro t ht
      rw [uIoc_of_le hpos] at ht
      rw [reflectedRate, ite_eq_left ht.1.le]
    refine ⟨hi.trans ((hab _ hx').congr he), ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi ((hab _ hx').congr he), hval,
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall he.symm), hu _ hx',
      reflectedState, ite_eq_left hpos, neg_zero, map_sub,
      fluxReflection_fixed hzero, fluxReflection_fixed hend]
    abel
  · obtain ⟨hi, hval⟩ := hneg x ⟨hx.1, le_of_not_ge hpos⟩
    exact ⟨hi, by rw [hval, reflectedState, ite_eq_right hpos, map_sub, fluxReflection_fixed hend]⟩

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

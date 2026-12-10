module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochPeriodicFlux
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Reflection identities for one physical period
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

private theorem ends : (-(1/2 : ℝ)) ≤ 1/2 := by norm_num

/-- The integral of an even function on one physical period is twice its
positive-half integral. -/
public theorem cellIntegral_even (f : ℝ → ℝ)
    (h : ∀ᵐ x : ℝ ∂volume, f (-x) = f x)
    (hi : IntervalIntegrable f volume 0 (1/2)) :
    (∫ x, f x ∂cellMeasure) = 2 * ∫ x in (0 : ℝ)..1/2, f x := by
  have hcomp : IntervalIntegrable (fun x => f (-x)) volume (-(1/2 : ℝ)) 0 := by
    simpa using (IntervalIntegrable.iff_comp_neg (f := f) (a := (1/2 : ℝ)) (b := 0)
      (by finiteness)).mp hi.symm
  have hneg : IntervalIntegrable f volume (-(1/2 : ℝ)) 0 :=
    (intervalIntegrable_congr_ae (ae_restrict_of_ae h)).mp hcomp
  unfold cellMeasure
  rw [← intervalIntegral.integral_of_le ends,← intervalIntegral.integral_add_adjacent_intervals hneg hi]
  have he : (∫ x in (-(1/2 : ℝ))..0, f x) =
      ∫ x in (-(1/2 : ℝ))..0, f (-x) := intervalIntegral.integral_congr_ae
    (by filter_upwards [h] with x hx _ using hx.symm)
  rw [he,intervalIntegral.integral_comp_neg,neg_zero,neg_neg]
  ring

/-- The integral of an odd function on one physical period vanishes. -/
public theorem cellIntegral_odd (f : ℝ → ℝ)
    (h : ∀ᵐ x : ℝ ∂volume, f (-x) = -f x)
    (hi : IntervalIntegrable f volume 0 (1/2)) :
    (∫ x, f x ∂cellMeasure) = 0 := by
  have hcomp : IntervalIntegrable (fun x => f (-x)) volume (-(1/2 : ℝ)) 0 := by
    simpa using (IntervalIntegrable.iff_comp_neg (f := f) (a := (1/2 : ℝ)) (b := 0)
      (by finiteness)).mp hi.symm
  have he : (fun x => -f (-x)) =ᵐ[volume.restrict (uIoc (-(1/2 : ℝ)) 0)] f := by
    filter_upwards [ae_restrict_of_ae h] with x hx
    rw [hx,neg_neg]
  have hneg : IntervalIntegrable f volume (-(1/2 : ℝ)) 0 := (intervalIntegrable_congr_ae he).mp hcomp.neg
  unfold cellMeasure
  rw [← intervalIntegral.integral_of_le ends,← intervalIntegral.integral_add_adjacent_intervals hneg hi]
  have hr : (∫ x in (-(1/2 : ℝ))..0, f x) =
      ∫ x in (-(1/2 : ℝ))..0, -f (-x) := intervalIntegral.integral_congr_ae
    (by filter_upwards [h] with x hx _; rw [hx,neg_neg])
  rw [hr,intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg,neg_zero,neg_neg,neg_add_cancel]

/-- Reflect the second quarter of a half-period onto the first quarter. -/
public theorem halfIntegral_fold (f a b : ℝ → ℝ)
    (ha : IntervalIntegrable a volume 0 (1/4))
    (hb : IntervalIntegrable (fun x => b (1/2-x)) volume (1/4) (1/2))
    (h₁ : EqOn f a (uIoc 0 (1/4))) (h₂ : EqOn f (fun x => b (1/2-x)) (uIoc (1/4) (1/2))) :
    IntervalIntegrable f volume 0 (1/2) ∧
      (∫ x in (0 : ℝ)..1/2, f x) = (∫ x in (0 : ℝ)..1/4, a x)+(∫ x in (0 : ℝ)..1/4, b x) := by
  have i₁ := ha.congr h₁.symm
  have i₂ := hb.congr h₂.symm
  refine ⟨i₁.trans i₂,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,
    intervalIntegral.integral_congr_ae (Eventually.of_forall h₁),
    intervalIntegral.integral_congr_ae (Eventually.of_forall h₂),
    intervalIntegral.integral_comp_sub_left (f := b)]
  norm_num

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

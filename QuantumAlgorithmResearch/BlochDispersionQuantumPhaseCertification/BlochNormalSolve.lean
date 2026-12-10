module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochLayerBinding
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochReflection

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Construct the actual periodic normal weak solutions
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- The upper semicell uses only the exact two material conductivities. -/
private theorem layerDensity_binary {M : ℕ} (label : Option (Fin M)) (x : ℝ) :
    normalStackConductivity (normalLayers label) x = 1 ∨
      normalStackConductivity (normalLayers label) x = 2 := by
  cases label <;> simp only [normalLayers, normalStackConductivity] <;> split_ifs <;> simp

private noncomputable def positiveState {M : ℕ} (label : Option (Fin M)) (κ α β : ℝ) :=
  let layers := normalLayers label
  normalStackFlow κ α β layers (normalShootingValue κ α β layers, 0)

private noncomputable def positiveRate {M : ℕ} (label : Option (Fin M)) (κ α β : ℝ) :=
  let layers := normalLayers label
  normalStackRate κ α β layers (normalShootingValue κ α β layers, 0)

/-- The half-cell initial value is the shooting value, with zero flux. -/
private theorem positiveState_zero {M : ℕ} (label : Option (Fin M)) (κ α β : ℝ) :
    (positiveState label κ α β 0).2 = 0 := by
  unfold positiveState
  rw [normalStackFlow_zero κ α β _ _ (normalLayers_valid label)]

/-- The end condition follows from the public half-cell shooting solve. -/
private theorem positiveState_half {M : ℕ} (label : Option (Fin M)) (κ α β : ℝ) (hk : 0 < κ) :
    (positiveState label κ α β (1/2)).2 = 0 := by
  unfold positiveState
  rw [← normalLayers_length label, normalStackFlow_at_end κ α β _ _ (normalLayers_valid label)]
  exact normalLayers_end_flux_zero label κ α β hk

/-- The reflected exact transfer has its piecewise velocity as a primitive
throughout the full cell. -/
private theorem reflectedPhysical_primitive {M : ℕ} (label : Option (Fin M)) (κ α β : ℝ)
    (hk : 0 < κ) {y : ℝ} (hy : y ∈ Icc (-(1/2 : ℝ)) (1/2)) :
    IntervalIntegrable (reflectedRate (positiveRate label κ α β)) volume (-(1/2 : ℝ)) y ∧
      (∫ t in (-(1/2 : ℝ))..y, reflectedRate (positiveRate label κ α β) t) =
        reflectedState (positiveState label κ α β) y - reflectedState (positiveState label κ α β) (-(1/2)) := by
  let L := normalLayers label
  let s : ℝ × ℝ := (normalShootingValue κ α β L, 0)
  have h (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1/2)) :=
    normalStackFlow_primitive κ α β L s hk.ne' (normalLayers_valid label) hx.1
      (by simpa only [L, normalLayers_length] using hx.2)
  have hz : normalStackFlow κ α β L s 0 = s :=
    normalStackFlow_zero κ α β L s (normalLayers_valid label)
  apply reflectedPrimitive (by norm_num : (0 : ℝ) < 1/2) (u := positiveState label κ α β)
    (f := positiveRate label κ α β)
  · intro x hx
    change (∫ t in (0 : ℝ)..x, normalStackRate κ α β L s t) =
      normalStackFlow κ α β L s x - normalStackFlow κ α β L s 0
    rw [hz]
    exact (h x hx).2
  · exact (h (1/2) ⟨by norm_num, le_rfl⟩).1
  · exact positiveState_zero label κ α β
  · exact positiveState_half label κ α β hk
  · exact hy

/-- An integrable primitive of square-integrable velocity can be projected
to a periodic scalar line field along any continuous linear coordinate. -/
private noncomputable def fieldOfTrajectory (u f : ℝ → ℝ × ℝ) (L : (ℝ × ℝ) →L[ℝ] ℝ)
    (hu : MemLp u 2 cellMeasure) (hf : MemLp f 2 cellMeasure)
    (hprim : ∀ y ∈ Icc (-(1/2 : ℝ)) (1/2),
      IntervalIntegrable f volume (-(1/2 : ℝ)) y ∧
        (∫ t in (-(1/2 : ℝ))..y, f t) = u y - u (-(1/2)))
    (hseam : u (-(1/2)) = u (1/2)) : PeriodicLineField ℝ where
  value := fun y => L (u y)
  derivative := fun y => L (f y)
  valueL2 := hu.continuousLinearMap_comp L
  derivativeL2 := hf.continuousLinearMap_comp L
  primitive := by
    intro y hy
    rw [L.intervalIntegral_comp_comm (hprim y hy).1, (hprim y hy).2, map_sub]
    ring
  seam := congrArg L hseam

/-- The trajectory and its piecewise derivative are both square integrable
on the bounded period. -/
private theorem reflectedPhysical_memLp {M : ℕ} (label : Option (Fin M)) (κ α β : ℝ)
    (hk : 0 < κ) :
    MemLp (reflectedState (positiveState label κ α β)) 2 cellMeasure ∧
      MemLp (reflectedRate (positiveRate label κ α β)) 2 cellMeasure := by
  let a : ℝ := -(1/2)
  let b : ℝ := 1/2
  let u := reflectedState (positiveState label κ α β)
  let f := reflectedRate (positiveRate label κ α β)
  have hab : a ≤ b := by norm_num [a,b]
  have hi := (reflectedPhysical_primitive label κ α β hk (y := b) ⟨hab,le_rfl⟩).1
  have he : Set.EqOn u (fun x => u a + ∫ t in a..x, f t) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have h := (reflectedPhysical_primitive label κ α β hk hx).2
    change (∫ t in a..x, f t) = u x - u a at h
    change u x = u a + ∫ t in a..x, f t
    rw [h]
    abel
  have hc : ContinuousOn u (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact (continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc)).congr he
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hC' (x : ℝ) (hx : x ∈ Icc (0 : ℝ) b) : ‖positiveState label κ α β x‖ ≤ C := by
    have hp := hC x ⟨by linarith only [hx.1, show a < 0 by norm_num [a]],hx.2⟩
    simpa only [u, reflectedState, ite_eq_left hx.1] using hp
  let vel := fun q (p : ℝ × ℝ) => (κ*p.2/q, κ*q*p.1-(α*q-β)/κ)
  have vel_cont (q : ℝ) : Continuous (vel q) := by unfold vel; fun_prop
  obtain ⟨D₁,hD₁⟩ := (isCompact_closedBall (0 : ℝ × ℝ) C).exists_bound_of_continuousOn
    (vel_cont 1).continuousOn
  obtain ⟨D₂,hD₂⟩ := (isCompact_closedBall (0 : ℝ × ℝ) C).exists_bound_of_continuousOn
    (vel_cont 2).continuousOn
  have hbnd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) b) : ‖positiveRate label κ α β x‖ ≤ max D₁ D₂ := by
    have hp : positiveState label κ α β x ∈ Metric.closedBall (0 : ℝ × ℝ) C := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hC' x hx
    have he' : positiveRate label κ α β x =
        vel (normalStackConductivity (normalLayers label) x) (positiveState label κ α β x) := rfl
    rw [he']
    rcases layerDensity_binary label x with h | h
    · rw [h]
      exact (hD₁ _ hp).trans (le_max_left _ _)
    · rw [h]
      exact (hD₂ _ hp).trans (le_max_right _ _)
  have hmir (p : ℝ × ℝ) : ‖-fluxReflection p‖ = ‖p‖ := by
    simp [fluxReflection, Prod.norm_def]
  have : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  constructor
  · refine MemLp.of_bound (C := C) ?_ ?_
    · exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun x hx => hC x (Ioc_subset_Icc_self hx))
  · refine MemLp.of_bound (C := max D₁ D₂) (hi.1.aestronglyMeasurable) ?_
    apply (ae_restrict_iff' measurableSet_Ioc).2
    refine .of_forall fun x hx => ?_
    change ‖reflectedRate (positiveRate label κ α β) x‖ ≤ _
    by_cases hx0 : 0 ≤ x
    · rw [reflectedRate, ite_eq_left hx0]
      exact hbnd x ⟨hx0,hx.2⟩
    · rw [reflectedRate, ite_eq_right hx0, hmir]
      exact hbnd (-x) ⟨by linarith only [le_of_not_ge hx0], by
        have h := hx.1
        change a < x at h
        dsimp [a,b] at *
        linarith only [h]⟩

/-- A physically bound periodic normal mode, including its continuous flux. -/
public structure ConstructedNormalMode {M : ℕ} (label : Option (Fin M)) (j : ℕ) where
  field : PeriodicLineField ℝ
  flux : PeriodicLineField ℝ
  constitutive : ∀ᵐ x ∂cellMeasure, flux.value x = normalProfile label x * field.derivative x
  force : ∀ᵐ x ∂cellMeasure, flux.derivative x =
    (modeKappa j)^2 * normalProfile label x * field.value x -
      modeSource (modeAlpha j) (modeBeta j) (normalProfile label) x

/-- The exact forced layer solve yields a periodic solution on the material's
whole cell. Its value is even and its actual flux is continuous and odd. -/
public noncomputable def constructNormalMode {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (hj : 0 < j) : ConstructedNormalMode label j := by
  let κ := modeKappa j
  let α := modeAlpha j
  let β := modeBeta j
  have hk : 0 < κ := (show 0 < 6 * (j : ℝ) by positivity).trans_le (kappa_lower j)
  let pos := positiveState label κ α β
  let vel := positiveRate label κ α β
  let u := reflectedState pos
  let f := reflectedRate vel
  have hp := reflectedPhysical_memLp label κ α β hk
  have hs : u (-(1/2)) = u (1/2) := by
    simp only [u, reflectedState, show ¬0 ≤ (-(1/2 : ℝ)) by norm_num,
      show (0 : ℝ) ≤ 1/2 by norm_num, ite_false, ite_true, neg_neg]
    exact fluxReflection_fixed (positiveState_half label κ α β hk)
  let U := fieldOfTrajectory u f (ContinuousLinearMap.fst ℝ ℝ ℝ) hp.1 hp.2
    (fun y hy => reflectedPhysical_primitive label κ α β hk hy) hs
  let J := fieldOfTrajectory u f (κ • ContinuousLinearMap.snd ℝ ℝ ℝ) hp.1 hp.2
    (fun y hy => reflectedPhysical_primitive label κ α β hk hy) hs
  have hsym := normalProfile_reflect_ae label
  have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  have hBoth : ∀ᵐ t ∂cellMeasure, J.value t = normalProfile label t * U.derivative t ∧
      J.derivative t = κ^2 * normalProfile label t * U.value t -
        modeSource α β (normalProfile label) t := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    filter_upwards [hsym,h0] with t he hn ht
    have hphys (x : ℝ) (hx : 0 < x) (hb : x ≤ 1/2) :
        vel x = (κ*(pos x).2/(normalProfile label x),
          κ*normalProfile label x*(pos x).1-(α*normalProfile label x-β)/κ) := by
      unfold vel positiveRate normalStackRate
      rw [normalStackConductivity_eq_profile label hx hb]
      rfl
    have hq : normalProfile label t ≠ 0 := by
      rcases normalProfile_binary label t with h | h <;> norm_num [h]
    by_cases ht0 : 0 ≤ t
    · simp only [U,J,fieldOfTrajectory,u,f,reflectedState,reflectedRate,ite_eq_left ht0,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
        smul_eq_mul, hphys t (lt_of_le_of_ne ht0 hn.symm) ht.2, modeSource]
      constructor <;> field_simp [hq, hk.ne']
    · have ht' : -t ≤ (1 : ℝ) / 2 := by linarith only [ht.1]
      simp only [U,J,fieldOfTrajectory,u,f,reflectedState,reflectedRate,ite_eq_right ht0,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
        smul_eq_mul, fluxReflection, ContinuousLinearMap.prod_apply, neg_apply,
        Prod.fst_neg, Prod.snd_neg, neg_neg,
        hphys (-t) (by linarith only [lt_of_not_ge ht0]) ht', he, modeSource]
      constructor <;> field_simp [hq, hk.ne']
  exact ⟨U,J, hBoth.mono (fun _ h => h.1), hBoth.mono (fun _ h => h.2)⟩

/-- Every positive mode of every promised material has an actual periodic
weak solution. The weak identity follows from periodic integration by parts. -/
public theorem constructNormalMode_weak {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (hj : 0 < j) : NormalModeEquation label j (constructNormalMode label j hj).field :=
  normalModeEquation_of_flux label j _ _ (constructNormalMode label j hj).constitutive
    (constructNormalMode label j hj).force


/-- On either half of the period the value of the constructed solution is
the value component of the exact positive-half trajectory. -/
public theorem constructNormalMode_value {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (hj : 0 < j) (x : ℝ) :
    (constructNormalMode label j hj).field.value x =
      (normalStackFlow (modeKappa j) (modeAlpha j) (modeBeta j) (normalLayers label)
        (normalShootingValue (modeKappa j) (modeAlpha j) (modeBeta j) (normalLayers label),0) |x|).1 := by
  let pos := positiveState label (modeKappa j) (modeAlpha j) (modeBeta j)
  change (reflectedState pos x).1 = (pos |x|).1
  by_cases hx : 0 ≤ x
  · rw [reflectedState, ite_eq_left hx, abs_of_nonneg hx]
  · rw [reflectedState, ite_eq_right hx, abs_of_neg (lt_of_not_ge hx)]
    rfl

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

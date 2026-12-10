module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochNormalSolve
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochNormalMaximum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Uniform flux bounds for the constructed modes
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

local notation "A" => (-(1/2 : ℝ))
local notation "B" => ((1/2 : ℝ))

/-- A pointwise almost-everywhere bound on the derivative gives the exact
Lipschitz bound on the whole periodic representative. -/
public theorem PeriodicLineField.abs_value_diff_le (J : PeriodicLineField ℝ) (C : ℝ)
    (hd : ∀ᵐ y ∂cellMeasure, |J.derivative y| ≤ C)
    {x y : ℝ} (hx : x ∈ Icc A B) (hy : y ∈ Icc A B) :
    |J.value y-J.value x| ≤ C*|y-x| := by
  unfold cellMeasure at hd
  rw [← J.integral_signed_derivative hx hy, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hd] with t ht ht'
  rw [Real.norm_eq_abs]
  apply ht
  unfold uIoc at ht'
  exact ⟨lt_of_le_of_lt (le_min hx.1 hy.1) ht'.1, ht'.2.trans (max_le hx.2 hy.2)⟩

/-- The flux bound comes from a subinterval of length one over the mode
frequency on which the amplitude cannot move by more than twice its bound. -/
private theorem flux_upper {M : ℕ} (label : Option (Fin M)) (κ G : ℝ)
    (v J : PeriodicLineField ℝ) (hk : 6 ≤ κ) (hG : 0 ≤ G)
    (hv : ∀ y ∈ Icc A B, |v.value y| ≤ G/κ^2)
    (hd : ∀ᵐ y ∂cellMeasure, |J.derivative y| ≤ 3*G)
    (hc : ∀ᵐ y ∂cellMeasure, J.value y = normalProfile label y * v.derivative y)
    {x : ℝ} (hx : x ∈ Icc A B) :
    J.value x ≤ 7*G/κ := by
  let L := 1/κ
  have hk0 : 0 < κ := by linarith only [hk]
  have hLp : 0 < L := by unfold L; positivity
  have hL : L ≤ 1/6 := by
    unfold L
    exact (div_le_iff₀ hk0).2 (by linarith only [hk])
  have hsegment : ∃ a b : ℝ, a ∈ Icc A B ∧ b ∈ Icc A B ∧ a ≤ x ∧ x ≤ b ∧ b-a = L := by
    by_cases hp : x+L ≤ B
    · exact ⟨x,x+L,hx,⟨by linarith only [hx.1,hLp],hp⟩,le_rfl,by linarith only [hLp],by ring⟩
    · exact ⟨x-L,x,⟨by linarith only [lt_of_not_ge hp,hL],by linarith only [hx.2,hLp]⟩,
        hx,by linarith only [hLp],le_rfl,by ring⟩
  obtain ⟨a,b,ha,hb,hax,hxb,hw⟩ := hsegment
  have hab : a ≤ b := hax.trans hxb
  by_contra! hbig
  let d := (J.value x - 3*G*L)/2
  have hd0 : 0 ≤ d := by
    have hdiv : 7*G/κ = 7*G*L := by unfold L; ring
    rw [hdiv] at hbig
    unfold d
    nlinarith only [hbig, mul_nonneg hG hLp.le]
  have hlower : ∀ᵐ y ∂volume.restrict (Ioc a b), d ≤ v.derivative y := by
    have hpart : Ioc a b ⊆ Ioc A B := fun _ h => ⟨ha.1.trans_lt h.1,h.2.trans hb.2⟩
    have hc' := ae_restrict_of_ae_restrict_of_subset hpart hc
    filter_upwards [hc', ae_restrict_mem measurableSet_Ioc] with y hcy hy
    have hY : y ∈ Icc A B := Ioc_subset_Icc_self (hpart hy)
    have hdist : |y-x| ≤ L := abs_le.mpr ⟨by linarith only [hy.1,hxb,hw],
      by linarith only [hy.2,hax,hw]⟩
    have hdiff := J.abs_value_diff_le (3*G) hd hx hY
    have hflo : J.value x - 3*G*L ≤ J.value y := by
      have hme := mul_le_mul_of_nonneg_left hdist (show 0 ≤ 3*G by positivity)
      linarith only [(abs_le.mp hdiff).1,hme]
    have hq : 0 < normalProfile label y ∧ normalProfile label y ≤ 2 := by
      rcases normalProfile_binary label y with h | h <;> norm_num [h]
    have hmul := mul_le_mul_of_nonneg_left hq.2 hd0
    have hdy : 2*d = J.value x - 3*G*L := by unfold d; ring
    have hdy' : d * normalProfile label y ≤ v.derivative y * normalProfile label y := by
      linarith only [hmul,hflo,hdy,hcy]
    exact le_of_mul_le_mul_right hdy' hq.1
  have hmono := integral_mono_ae
    (integrable_const (μ := volume.restrict (Ioc a b)) d)
    (v.intervalIntegrable_subinterval ha hb).1 hlower
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const, smul_eq_mul, hw, v.integral_signed_derivative ha hb] at hmono
  have hdiff : v.value b - v.value a ≤ 2*G/κ^2 := by
    rw [mul_div_assoc]
    linarith only [(abs_le.mp (hv b hb)).2,(abs_le.mp (hv a ha)).1]
  have hh := hmono.trans hdiff
  unfold d L at hh
  field_simp [hk0.ne'] at hh hbig
  nlinarith only [hh,hbig]

/-- The actual continuous flux has uniform magnitude at most seven times
the source majorant divided by the mode frequency. -/
public theorem constructedFlux_bound {M : ℕ} (label : Option (Fin M)) (j : ℕ) (hj : 0 < j)
    (S : ConstructedNormalMode label j) {x : ℝ} (hx : x ∈ Icc A B) :
    |S.flux.value x| ≤ 7*sourceMajorant j/modeKappa j := by
  let κ := modeKappa j
  let G := sourceMajorant j
  have hk : 6 ≤ κ := by
    have h := kappa_lower j
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith only [h,hj']
  have hG : 0 ≤ G := by unfold G sourceMajorant; positivity
  have weak := normalModeEquation_of_flux label j _ _ S.constitutive S.force
  have hv (y : ℝ) (hy : y ∈ Icc A B) : |S.field.value y| ≤ G/κ^2 :=
    normalMode_valueBound label j hj _ weak hy
  have hd : ∀ᵐ y ∂cellMeasure, |S.flux.derivative y| ≤ 3*G := by
    filter_upwards [S.force, ae_restrict_mem (μ := volume) (s := Ioc A B) measurableSet_Ioc] with y h hy
    have hq : |normalProfile label y| ≤ 2 := by
      rcases normalProfile_binary label y with h₁ | h₁ <;> norm_num [h₁]
    have hf := physical_modeSource_bound label j y
    have huv := hv y (Ioc_subset_Icc_self hy)
    have htriangle := abs_sub_le ((modeKappa j)^2*normalProfile label y*S.field.value y) 0
      (modeSource (modeAlpha j) (modeBeta j) (normalProfile label) y)
    simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (modeKappa j))] at htriangle
    rw [h]
    refine htriangle.trans ?_
    change κ^2 * |normalProfile label y| * |S.field.value y| +
      |modeSource (modeAlpha j) (modeBeta j) (normalProfile label) y| ≤ 3*G
    rw [mul_assoc]
    have hmul := mul_le_mul hq huv (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    have hmul' := mul_le_mul_of_nonneg_left hmul (sq_nonneg κ)
    have hG' : κ^2 * (2 * (G/κ^2)) = 2*G := by
      have hk' : κ ≠ 0 := by linarith only [hk]
      field_simp [hk']
    rw [hG'] at hmul'
    change _ ≤ G at hf
    linarith only [hmul',hf]
  have hp := flux_upper label κ G S.field S.flux hk hG hv hd S.constitutive hx
  have hv' : ∀ y ∈ Icc A B, |S.field.neg.value y| ≤ G/κ^2 :=
    fun y hy => by simpa only [PeriodicLineField.neg, abs_neg] using hv y hy
  have hd' : ∀ᵐ y ∂cellMeasure, |S.flux.neg.derivative y| ≤ 3*G := by
    simpa only [PeriodicLineField.neg, abs_neg] using hd
  have hc' : ∀ᵐ y ∂cellMeasure, S.flux.neg.value y = normalProfile label y * S.field.neg.derivative y := by
    filter_upwards [S.constitutive] with y hy
    simp only [PeriodicLineField.neg, mul_neg, hy]
  have hn := flux_upper label κ G S.field.neg S.flux.neg hk hG hv' hd' hc' hx
  exact abs_le.mpr ⟨neg_le.mp hn,hp⟩

/-- Since every conductivity is at least one, the same flux bound controls
the weak derivative almost everywhere. -/
public theorem constructedDerivative_bound {M : ℕ} (label : Option (Fin M)) (j : ℕ) (hj : 0 < j)
    (S : ConstructedNormalMode label j) :
    ∀ᵐ y ∂cellMeasure, |S.field.derivative y| ≤ 7*sourceMajorant j/modeKappa j := by
  filter_upwards [S.constitutive, ae_restrict_mem (μ := volume) (s := Ioc A B) measurableSet_Ioc] with y hy hc
  have hq : 1 ≤ |normalProfile label y| := by
    rcases normalProfile_binary label y with h | h <;> norm_num [h]
  have h := constructedFlux_bound label j hj S (Ioc_subset_Icc_self hc)
  rw [hy, abs_mul] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) hq).trans h

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

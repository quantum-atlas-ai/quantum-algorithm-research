module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochStackFlow
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochGap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Bind the public transfer layers to the promised material
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- The exact segment conductivities are those of the actual normal material
on the positive half period, with the same half-open endpoints. -/
public theorem normalStackConductivity_eq_profile {M : ℕ} (label : Option (Fin M))
    {x : ℝ} (hx : 0 < x) (hhalf : x ≤ 1/2) :
    normalStackConductivity (normalLayers label) x = normalProfile label x := by
  cases label with
  | none =>
    by_cases h : x ≤ 1/4
    · rw [normalEmpty_low M ⟨by linarith only [hx],h⟩]
      simp only [normalLayers, normalStackConductivity, ite_eq_left h]
    · rw [normalEmpty_high M (lt_of_not_ge h)]
      have h₂ : x - 1/4 ≤ 1/4 := by linarith only [hhalf]
      simp only [normalLayers, normalStackConductivity, ite_eq_right h, ite_eq_left h₂]
  | some i =>
    let u := lowStart i
    let h := exchangeWidth M
    let v := u+3/8
    obtain ⟨hu,hu'⟩ := low_bounds i
    change 1/16 ≤ u at hu
    change u+h ≤ 1/8 at hu'
    have hpos : 0 < h := width_pos i
    have hv : (7 : ℝ)/16 ≤ v := by unfold v; linarith only [hu]
    rw [profile_pos_half i x hx.le]
    change normalStackConductivity
      [⟨u,1⟩, ⟨h,2⟩, ⟨1/4-u-h,1⟩, ⟨v-1/4,2⟩, ⟨h,1⟩, ⟨1/2-v-h,2⟩] x =
      normalProfile (none : Option (Fin M)) x + strip u (u+h) x - strip v (v+h) x
    have h₁ : x-u ≤ h ↔ x ≤ u+h := by constructor <;> intro hh <;> linarith only [hh]
    have h₂ : x-u-h ≤ 1/4-u-h ↔ x ≤ 1/4 := by constructor <;> intro hh <;> linarith only [hh]
    have h₃ : x-u-h-(1/4-u-h) ≤ v-1/4 ↔ x ≤ v := by constructor <;> intro hh <;> linarith only [hh]
    have h₄ : x-u-h-(1/4-u-h)-(v-1/4) ≤ h ↔ x ≤ v+h := by constructor <;> intro hh <;> linarith only [hh]
    have h₅ : x-u-h-(1/4-u-h)-(v-1/4)-h ≤ 1/2-v-h := by linarith only [hhalf]
    simp only [normalStackConductivity, h₁,h₂,h₃,h₄, ite_eq_left h₅]
    by_cases ha : x ≤ u
    · have hl : x ∉ Ioc u (u+h) := fun hb => not_lt_of_ge ha hb.1
      have hh : x ∉ Ioc v (v+h) := fun hb => by linarith only [ha,hu',hv,hpos,hb.1]
      have hb : x ∈ Ioc (-(1/4 : ℝ)) (1/4) := ⟨by linarith only [hx], by linarith only [ha,hu',hpos]⟩
      rw [ite_eq_left ha, normalEmpty_low M hb]
      simp only [strip, indicator_of_notMem hl, indicator_of_notMem hh, add_zero, sub_zero]
    · rw [ite_eq_right ha]
      by_cases hb : x ≤ u+h
      · have hl : x ∈ Ioc u (u+h) := ⟨lt_of_not_ge ha,hb⟩
        have hh : x ∉ Ioc v (v+h) := fun hc => by linarith only [hb,hu',hv,hc.1]
        have he : x ∈ Ioc (-(1/4 : ℝ)) (1/4) := ⟨by linarith only [hx], by linarith only [hb,hu']⟩
        rw [ite_eq_left hb, normalEmpty_low M he]
        simp only [strip, indicator_of_mem hl, indicator_of_notMem hh, sub_zero]
        norm_num
      · rw [ite_eq_right hb]
        have hl : x ∉ Ioc u (u+h) := fun hc => hb hc.2
        by_cases hc : x ≤ 1/4
        · have hh : x ∉ Ioc v (v+h) := fun he => by linarith only [hv,he.1,hc]
          rw [ite_eq_left hc, normalEmpty_low M ⟨by linarith only [hx],hc⟩]
          simp only [strip, indicator_of_notMem hl, indicator_of_notMem hh, add_zero, sub_zero]
        · rw [ite_eq_right hc, normalEmpty_high M (lt_of_not_ge hc)]
          by_cases he : x ≤ v
          · have hh : x ∉ Ioc v (v+h) := fun hf => not_lt_of_ge he hf.1
            rw [ite_eq_left he]
            simp only [strip, indicator_of_notMem hl, indicator_of_notMem hh, add_zero, sub_zero]
          · rw [ite_eq_right he]
            by_cases hf : x ≤ v+h
            · have hh : x ∈ Ioc v (v+h) := ⟨lt_of_not_ge he,hf⟩
              rw [ite_eq_left hf]
              simp only [strip, indicator_of_notMem hl, indicator_of_mem hh, add_zero]
              norm_num
            · have hh : x ∉ Ioc v (v+h) := fun hg => hf hg.2
              rw [ite_eq_right hf]
              simp only [strip, indicator_of_notMem hl, indicator_of_notMem hh, add_zero, sub_zero]

/-- Opposite half-open strips agree under reflection apart from endpoints. -/
private theorem strip_reflect_ae (l r : ℝ) :
    (fun x => strip (-r) (-l) (-x)) =ᵐ[(volume : Measure ℝ)] strip l r := by
  have hl : ∀ᵐ x : ℝ ∂volume, x ≠ l := by simp [ae_iff]
  have hr : ∀ᵐ x : ℝ ∂volume, x ≠ r := by simp [ae_iff]
  filter_upwards [hl,hr] with x hL hR
  have he : -x ∈ Ioc (-r) (-l) ↔ x ∈ Ioc l r := by
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨lt_of_le_of_ne (by linarith only [h₂]) hL.symm, by linarith only [h₁]⟩
    · rintro ⟨h₁,h₂⟩
      have h₃ := lt_of_le_of_ne h₂ hR
      exact ⟨by linarith only [h₃], by linarith only [h₁]⟩
  by_cases hx : x ∈ Ioc l r
  · simp only [strip, indicator_of_mem hx, indicator_of_mem (he.mpr hx)]
  · simp only [strip, indicator_of_notMem hx, indicator_of_notMem (mt he.mp hx)]

/-- The physical material is reflection-symmetric as a coefficient in weak
integrals. No equality at the half-open seam points is required. -/
public theorem normalProfile_reflect_ae {M : ℕ} (label : Option (Fin M)) :
    (fun x => normalProfile label (-x)) =ᵐ[(volume : Measure ℝ)] normalProfile label := by
  have hbase := strip_reflect_ae (-(1/4 : ℝ)) (1/4)
  simp only [neg_neg] at hbase
  cases label with
  | none =>
    filter_upwards [hbase] with y hy
    simpa only [normalProfile] using congrArg (2 - ·) hy
  | some i =>
    let u := lowStart i
    let h := exchangeWidth M
    let v := u+3/8
    have hu := strip_reflect_ae u (u+h)
    have hun := strip_reflect_ae (-u-h) (-u)
    have hv := strip_reflect_ae v (v+h)
    have hvn := strip_reflect_ae (-v-h) (-v)
    simp only [neg_add_rev, ← sub_eq_add_neg] at hu hv
    simp only [neg_neg, neg_sub, sub_neg_eq_add] at hun hvn
    filter_upwards [hbase,hu,hun,hv,hvn] with y h0 h1 h2 h3 h4
    change 2 - strip (-(1/4)) (1/4) (-y) + strip u (u+h) (-y) +
      strip (-u-h) (-u) (-y) - strip v (v+h) (-y) - strip (-v-h) (-v) (-y) =
      2 - strip (-(1/4)) (1/4) y + strip u (u+h) y +
      strip (-u-h) (-u) y - strip v (v+h) y - strip (-v-h) (-v) y
    change strip (-(1/4 : ℝ)) (1/4) (-y) = _ at h0
    change strip (-h-u) (-u) (-y) = _ at h1
    rw [add_comm h u] at h2
    change strip u (u+h) (-y) = _ at h2
    change strip (-h-v) (-v) (-y) = _ at h3
    rw [add_comm h v] at h4
    change strip v (v+h) (-y) = _ at h4
    rw [show (-u-h) = -h-u by ring, show (-v-h) = -h-v by ring, h0,h1,h2,h3,h4]
    rw [← show -u-h = -h-u by ring, ← show -v-h = -h-v by ring]
    ring

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

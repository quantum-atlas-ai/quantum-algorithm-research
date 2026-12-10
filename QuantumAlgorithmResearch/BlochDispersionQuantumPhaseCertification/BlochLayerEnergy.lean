module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochNormalSolve

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Exact layer work of the physical weak solution
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- Work of the constant source over one public layer, computed from the
normalized flux difference and the affine forcing. -/
@[expose] public noncomputable def normalLayerWork (κ α β q len : ℝ) (s : ℝ × ℝ) : ℝ :=
  (α*q-β)/(κ^2*q) * (κ*((normalLayerFlow κ α β q len s).2-s.2)+(α*q-β)*len)

/-- The one-layer work expression equals the exact source-value pairing. -/
public theorem normalLayerWork_eq_integral (κ α β q len : ℝ) (s : ℝ × ℝ)
    (hk : κ ≠ 0) (hq : q ≠ 0) :
    (∫ x in (0 : ℝ)..len, (α*q-β)*(normalLayerFlow κ α β q x s).1) =
      normalLayerWork κ α β q len s := by
  let v := fun x => (normalLayerFlow κ α β q x s).1
  have hV : Continuous v := by unfold v normalLayerFlow; fun_prop
  have hI : IntervalIntegrable v volume 0 len := hV.intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => κ*(normalLayerFlow κ α β q x s).2)
    (f' := fun x => κ^2*q*v x-(α*q-β))
    (fun x _ => normalLayerFlow_flux_deriv κ α β q x s hk hq)
    ((hI.const_mul (κ^2*q)).sub intervalIntegrable_const)
  rw [intervalIntegral.integral_sub (hI.const_mul (κ^2*q)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    normalLayerFlow_zero] at h
  change (∫ x in (0 : ℝ)..len, (α*q-β)*v x) = _
  rw [intervalIntegral.integral_const_mul]
  unfold normalLayerWork
  have he : (∫ x in (0 : ℝ)..len, v x) =
      (κ*((normalLayerFlow κ α β q len s).2-s.2)+(α*q-β)*len)/(κ^2*q) := by
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hk) hq)).2
    linarith only [h]
  rw [he]
  ring

/-- Evaluate the positive-half pairing by assembling the actual layer
contributions in order. -/
@[expose] public noncomputable def normalStackWork (κ α β : ℝ) :
    List NormalLayer → (ℝ × ℝ) → ℝ
  | [], _ => 0
  | L :: rest, s =>
    normalLayerWork κ α β L.conductivity L.length s +
      normalStackWork κ α β rest (normalLayerFlow κ α β L.conductivity L.length s)

/-- At each point of a stack this is the true force times the value. -/
@[expose] public noncomputable def normalStackWorkDensity (κ α β : ℝ) (layers : List NormalLayer)
    (s : ℝ × ℝ) (x : ℝ) : ℝ :=
  (α * normalStackConductivity layers x - β) * (normalStackFlow κ α β layers s x).1

/-- Exact summation of layer work agrees with integration along the complete
trajectory, including any zero length terminal layer. -/
public theorem normalStackWork_eq_integral (κ α β : ℝ) (layers : List NormalLayer) (s : ℝ × ℝ)
    (hk : κ ≠ 0) (hvalid : ∀ L ∈ layers, 0 ≤ L.length ∧ 0 < L.conductivity) :
    let len := (layers.map NormalLayer.length).sum
    IntervalIntegrable (normalStackWorkDensity κ α β layers s) volume 0 len ∧
      (∫ x in (0 : ℝ)..len, normalStackWorkDensity κ α β layers s x) = normalStackWork κ α β layers s := by
  induction layers generalizing s with
  | nil => simp [normalStackWork]
  | cons L rest ih =>
    let d := L.length
    let q := L.conductivity
    let t := normalLayerFlow κ α β q d s
    let len := (rest.map NormalLayer.length).sum
    have hL := hvalid L List.mem_cons_self
    have hrest : ∀ a ∈ rest, 0 ≤ a.length ∧ 0 < a.conductivity :=
      fun a ha => hvalid a (List.mem_cons_of_mem _ ha)
    have hl : 0 ≤ len := List.sum_nonneg fun z hz => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      exact (hrest a ha).1
    let F := fun x => (α*q-β)*(normalLayerFlow κ α β q x s).1
    have hF : Continuous F := by unfold F normalLayerFlow; fun_prop
    have hI : IntervalIntegrable F volume 0 d := hF.intervalIntegrable _ _
    have hfirst : EqOn F (normalStackWorkDensity κ α β (L :: rest) s) (uIoc 0 d) := by
      intro y hy
      have hL' : 0 ≤ d := hL.1
      rw [uIoc_of_le hL'] at hy
      have hY : y ≤ L.length := hy.2
      simp only [F, q, normalStackWorkDensity, normalStackConductivity, normalStackFlow, ite_eq_left hY]
    obtain ⟨hi,hval⟩ := ih t hrest
    have hshift : IntervalIntegrable (fun x => normalStackWorkDensity κ α β rest t (x-d))
        volume d (d+len) := by
      have h := hi.comp_sub_right d
      rw [show (0 : ℝ)+d = d by ring, show (rest.map NormalLayer.length).sum+d = d+len by dsimp [len]; ring] at h
      exact h
    have hpos : d ≤ d+len := le_add_of_nonneg_right hl
    have htail : EqOn (fun x => normalStackWorkDensity κ α β rest t (x-d))
        (normalStackWorkDensity κ α β (L :: rest) s) (uIoc d (d+len)) := by
      intro y hy
      rw [uIoc_of_le hpos] at hy
      have hNY : ¬y ≤ L.length := not_le_of_gt hy.1
      simp only [normalStackWorkDensity, normalStackConductivity, normalStackFlow, ite_eq_right hNY, t, q, d]
    change IntervalIntegrable (normalStackWorkDensity κ α β (L :: rest) s) volume 0 (d+len) ∧ _
    refine ⟨(hI.congr hfirst).trans (hshift.congr htail), ?_⟩
    change (∫ x in (0 : ℝ)..d+len, normalStackWorkDensity κ α β (L :: rest) s x) =
      normalLayerWork κ α β q d s + normalStackWork κ α β rest t
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI.congr hfirst) (hshift.congr htail),
      intervalIntegral.integral_congr_ae (Eventually.of_forall hfirst.symm),
      intervalIntegral.integral_congr_ae (Eventually.of_forall htail.symm),
      intervalIntegral.integral_comp_sub_right, sub_self, add_sub_cancel_left, hval]
    exact congrArg (· + normalStackWork κ α β rest t) (normalLayerWork_eq_integral κ α β q d s hk hL.2.ne')

/-- The positive-mode energy used by the interval certificate equals twice
the work produced by the published layer geometry and exact shooting. -/
public theorem normalModeVariational_eq_layerWork {M : ℕ} (label : Option (Fin M)) (j : ℕ) (hj : 0 < j) :
    normalModeVariational label j =
      2 * normalStackWork (modeKappa j) (modeAlpha j) (modeBeta j) (normalLayers label)
        (normalShootingValue (modeKappa j) (modeAlpha j) (modeBeta j) (normalLayers label),0) := by
  let κ := modeKappa j
  let α := modeAlpha j
  let β := modeBeta j
  let L := normalLayers label
  let s : ℝ × ℝ := (normalShootingValue κ α β L,0)
  let g := normalStackWorkDensity κ α β L s
  let u := (constructNormalMode label j hj).field
  let f := fun x => modeSource α β (normalProfile label) x * u.value x
  have hk : 0 < κ := (show 0 < 6 * (j : ℝ) by positivity).trans_le (kappa_lower j)
  have hw := normalStackWork_eq_integral κ α β L s hk.ne' (normalLayers_valid label)
  change IntervalIntegrable g volume 0 (L.map NormalLayer.length).sum ∧
    (∫ x in (0 : ℝ)..(L.map NormalLayer.length).sum, g x) = normalStackWork κ α β L s at hw
  rw [show (L.map NormalLayer.length).sum = 1/2 from normalLayers_length label] at hw
  have hpos : EqOn f g (uIoc 0 (1/2)) := by
    intro y hy
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)] at hy
    unfold f g normalStackWorkDensity modeSource
    rw [show u.value y = (normalStackFlow κ α β L s |y|).1 from constructNormalMode_value label j hj y,
      abs_of_pos hy.1, normalStackConductivity_eq_profile label hy.1 hy.2]
  have hQ := normalProfile_reflect_ae label
  have hneg : ∀ᵐ y : ℝ ∂volume, y ∈ uIoc (-(1/2 : ℝ)) 0 → f y = g (-y) := by
    have h0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by simp [ae_iff]
    filter_upwards [hQ,h0] with y hq hn hy
    rw [uIoc_of_le (by norm_num : -(1/2 : ℝ) ≤ 0)] at hy
    have hYn : y < 0 := lt_of_le_of_ne hy.2 hn
    unfold f g normalStackWorkDensity modeSource
    rw [show u.value y = (normalStackFlow κ α β L s |y|).1 from constructNormalMode_value label j hj y,
      abs_of_neg hYn, normalStackConductivity_eq_profile label (by linarith only [hYn])
        (by linarith only [hy.1]), hq]
  have hIpos := hw.1.congr hpos.symm
  have hIneg : IntervalIntegrable f volume (-(1/2 : ℝ)) 0 := by
    have hi : IntervalIntegrable (fun x => g (-x)) volume (-(1/2 : ℝ)) 0 := by
      simpa using (IntervalIntegrable.iff_comp_neg (f := g) (a := (1/2 : ℝ)) (b := 0) (by finiteness)).mp
        hw.1.symm
    exact (intervalIntegrable_congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hneg)).mpr hi
  rw [normalModeVariational_eq_weak label j u (constructNormalMode_weak label j hj)]
  change (∫ x, f x ∂cellMeasure) = 2 * normalStackWork κ α β L s
  change (∫ x in Ioc (-(1/2 : ℝ)) (1/2), f x) = _
  rw [← intervalIntegral.integral_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2),
    ← intervalIntegral.integral_add_adjacent_intervals hIneg hIpos,
    intervalIntegral.integral_congr_ae hneg, intervalIntegral.integral_comp_neg,
    intervalIntegral.integral_congr_ae (Eventually.of_forall hpos), neg_zero, neg_neg, hw.2]
  ring

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

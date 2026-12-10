module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochLayerFlow
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochPeriodicFlux
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Piecewise normal flow and its exact primitive
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- Read the layer covering a coordinate measured from the beginning of
the stack. Right endpoints use the conductivity of the layer just traversed. -/
@[expose] public noncomputable def normalStackConductivity : List NormalLayer → ℝ → ℝ
  | [], _ => 1
  | L :: rest, x => if x ≤ L.length then L.conductivity
      else normalStackConductivity rest (x-L.length)

/-- Evaluate the actual transfer trajectory at a coordinate inside the stack. -/
@[expose] public noncomputable def normalStackFlow (κ α β : ℝ) :
    List NormalLayer → (ℝ × ℝ) → ℝ → ℝ × ℝ
  | [], s, _ => s
  | L :: rest, s, x =>
    if x ≤ L.length then normalLayerFlow κ α β L.conductivity x s
    else normalStackFlow κ α β rest
      (normalLayerFlow κ α β L.conductivity L.length s) (x-L.length)

/-- Velocity of value and normalized flux in the layer covering the coordinate. -/
@[expose] public noncomputable def normalStackRate (κ α β : ℝ) (layers : List NormalLayer)
    (s : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  let q := normalStackConductivity layers x
  let p := normalStackFlow κ α β layers s x
  (κ*p.2/q, κ*q*p.1-(α*q-β)/κ)

/-- Zero displacement through a stack starts at the chosen initial state. -/
public theorem normalStackFlow_zero (κ α β : ℝ) (layers : List NormalLayer) (s : ℝ × ℝ)
    (hvalid : ∀ L ∈ layers, 0 ≤ L.length ∧ 0 < L.conductivity) :
    normalStackFlow κ α β layers s 0 = s := by
  cases layers with
  | nil => rfl
  | cons L rest =>
    rw [normalStackFlow, ite_eq_left (hvalid L List.mem_cons_self).1, normalLayerFlow_zero]

/-- A list of nonnegative lengths summing to zero consists of zero transfers. -/
private theorem normalStackEnd_zero_length (κ α β : ℝ) (layers : List NormalLayer) (s : ℝ × ℝ)
    (hvalid : ∀ L ∈ layers, 0 ≤ L.length ∧ 0 < L.conductivity)
    (hlen : (layers.map NormalLayer.length).sum = 0) :
    normalStackEnd κ α β layers s = s := by
  induction layers generalizing s with
  | nil => rfl
  | cons L rest ih =>
    have hrest : ∀ L ∈ rest, 0 ≤ L.length ∧ 0 < L.conductivity :=
      fun l h => hvalid l (List.mem_cons_of_mem _ h)
    have hs : 0 ≤ (rest.map NormalLayer.length).sum :=
      List.sum_nonneg fun z hz => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hz
        exact (hrest l hl).1
    have h0 := (hvalid L List.mem_cons_self).1
    simp only [List.map_cons, List.sum_cons] at hlen
    have hL : L.length = 0 := by linarith only [h0, hs, hlen]
    change normalStackEnd κ α β rest (normalLayerFlow κ α β L.conductivity L.length s) = s
    rw [hL, normalLayerFlow_zero]
    exact ih s hrest (by linarith only [hL,hlen])

/-- At the stack endpoint the continuous trajectory equals the exact
composition of layer transfers, including zero terminal lengths. -/
public theorem normalStackFlow_at_end (κ α β : ℝ) (layers : List NormalLayer) (s : ℝ × ℝ)
    (hvalid : ∀ L ∈ layers, 0 ≤ L.length ∧ 0 < L.conductivity) :
    normalStackFlow κ α β layers s (layers.map NormalLayer.length).sum =
      normalStackEnd κ α β layers s := by
  induction layers generalizing s with
  | nil => rfl
  | cons L rest ih =>
    have hrest : ∀ L ∈ rest, 0 ≤ L.length ∧ 0 < L.conductivity :=
      fun l h => hvalid l (List.mem_cons_of_mem _ h)
    have hs : 0 ≤ (rest.map NormalLayer.length).sum :=
      List.sum_nonneg fun z hz => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hz
        exact (hrest l hl).1
    simp only [List.map_cons, List.sum_cons, normalStackFlow]
    by_cases hleft : L.length + (rest.map NormalLayer.length).sum ≤ L.length
    · have h0 : (rest.map NormalLayer.length).sum = 0 := by linarith only [hs,hleft]
      rw [ite_eq_left hleft, h0, add_zero]
      exact (normalStackEnd_zero_length κ α β rest _ hrest h0).symm
    · rw [ite_eq_right hleft, add_sub_cancel_left]
      exact ih _ hrest

/-- Single-layer velocity is the exact differentiable two-component
trajectory, with the second component normalized by the frequency. -/
private theorem singleRate_deriv (κ α β q x : ℝ) (s : ℝ × ℝ)
    (hκ : κ ≠ 0) (hq : q ≠ 0) :
    HasDerivAt (fun y => normalLayerFlow κ α β q y s)
      (κ*(normalLayerFlow κ α β q x s).2/q,
        κ*q*(normalLayerFlow κ α β q x s).1-(α*q-β)/κ) x := by
  have hv := normalLayerFlow_value_deriv κ α β q x s hq
  have hj := (normalLayerFlow_flux_deriv κ α β q x s hκ hq).div_const κ
  have h : HasDerivAt (fun y => (normalLayerFlow κ α β q y s).2)
      (κ*q*(normalLayerFlow κ α β q x s).1-(α*q-β)/κ) x := by
    convert hj using 1
    · funext y
      rw [mul_div_cancel_left₀ _ hκ]
    · field_simp
  exact hv.prodMk h

/-- The stack trajectory is an integral primitive of its actual
piecewise velocity on the whole interval. -/
public theorem normalStackFlow_primitive (κ α β : ℝ) (layers : List NormalLayer) (s : ℝ × ℝ)
    (hκ : κ ≠ 0) (hvalid : ∀ L ∈ layers, 0 ≤ L.length ∧ 0 < L.conductivity)
    {x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ (layers.map NormalLayer.length).sum) :
    IntervalIntegrable (normalStackRate κ α β layers s) volume 0 x ∧
      (∫ y in (0 : ℝ)..x, normalStackRate κ α β layers s y) =
        normalStackFlow κ α β layers s x - s := by
  induction layers generalizing s x with
  | nil =>
    have h : x = 0 := le_antisymm hxt hx
    subst x
    simp [normalStackFlow]
  | cons L rest ih =>
    have hL := hvalid L List.mem_cons_self
    have hrest : ∀ a ∈ rest, 0 ≤ a.length ∧ 0 < a.conductivity :=
      fun a ha => hvalid a (List.mem_cons_of_mem _ ha)
    let q := L.conductivity
    let d := L.length
    let layer := fun z => normalLayerFlow κ α β q z s
    let g := fun z => (κ*(layer z).2/q, κ*q*(layer z).1-(α*q-β)/κ)
    have hcont : Continuous g := by unfold g layer normalLayerFlow; fun_prop
    have hfirst {y : ℝ} (hy : 0 ≤ y) (hyd : y ≤ d) :
        IntervalIntegrable (normalStackRate κ α β (L :: rest) s) volume 0 y ∧
          (∫ z in (0 : ℝ)..y, normalStackRate κ α β (L :: rest) s z) = layer y - s := by
      have hg : IntervalIntegrable g volume 0 y := hcont.intervalIntegrable _ _
      have he : EqOn g (normalStackRate κ α β (L :: rest) s) (uIoc 0 y) := by
        intro z hz
        rw [uIoc_of_le hy] at hz
        have hzd : z ≤ L.length := hz.2.trans hyd
        simp only [g, q, layer, normalStackRate, normalStackConductivity, normalStackFlow, ite_eq_left hzd]
      refine ⟨hg.congr he, ?_⟩
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall he.symm)]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := layer) (fun z _ => singleRate_deriv κ α β q z s hκ hL.2.ne') hg,
        show layer 0 = s from normalLayerFlow_zero κ α β q s]
    by_cases hl : x ≤ d
    · obtain ⟨hi, he⟩ := hfirst hx hl
      change x ≤ L.length at hl
      exact ⟨hi, by simpa only [normalStackFlow, ite_eq_left hl] using he⟩
    · have hdx : d ≤ x := le_of_not_ge hl
      have hsub : x-d ≤ (rest.map NormalLayer.length).sum := by
        simp only [List.map_cons, List.sum_cons] at hxt
        exact (sub_le_iff_le_add).2 (by simpa only [add_comm] using hxt)
      obtain ⟨hi, he⟩ := ih (layer d) hrest (sub_nonneg.mpr hdx) hsub
      have hab : IntervalIntegrable (fun z => normalStackRate κ α β rest (layer d) (z-d)) volume d x := by
        simpa only [zero_add, sub_add_cancel] using hi.comp_sub_right d
      have heq : EqOn (fun z => normalStackRate κ α β rest (layer d) (z-d))
          (normalStackRate κ α β (L :: rest) s) (uIoc d x) := by
        intro z hz
        rw [uIoc_of_le hdx] at hz
        have hn : ¬z ≤ L.length := not_le_of_gt hz.1
        simp only [normalStackFlow, normalStackConductivity, normalStackRate, ite_eq_right hn, layer, q, d]
      obtain ⟨hf, hf'⟩ := hfirst hL.1 le_rfl
      refine ⟨hf.trans (hab.congr heq), ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hf (hab.congr heq), hf',
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq.symm),
        intervalIntegral.integral_comp_sub_right, sub_self, he]
      change layer d - s + (normalStackFlow κ α β rest (layer d) (x-d) - layer d) = _
      rw [normalStackFlow, ite_eq_right hl]
      abel

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

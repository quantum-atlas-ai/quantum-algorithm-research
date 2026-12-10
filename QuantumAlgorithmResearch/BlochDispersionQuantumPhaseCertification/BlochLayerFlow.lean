module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochRaw
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Exact positive-half transfer for the normal equation
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- Segment length and constant conductivity. -/
public structure NormalLayer where
  length : ℝ
  conductivity : ℝ

/-- The public segment geometry on the positive half-cell. A terminal zero
length is allowed when the exchanged high strip reaches the endpoint. -/
@[expose] public noncomputable def normalLayers {M : ℕ} (label : Option (Fin M)) :
    List NormalLayer :=
  match label with
  | none => [⟨1/4,1⟩, ⟨1/4,2⟩]
  | some i =>
    let u := lowStart i
    let h := exchangeWidth M
    let v := u + 3/8
    [⟨u,1⟩, ⟨h,2⟩, ⟨1/4-u-h,1⟩, ⟨v-1/4,2⟩, ⟨h,1⟩, ⟨1/2-v-h,2⟩]

/-- The public layers cover exactly the positive half reference period. -/
public theorem normalLayers_length {M : ℕ} (label : Option (Fin M)) :
    ((normalLayers label).map NormalLayer.length).sum = 1/2 := by
  cases label with
  | none => norm_num [normalLayers]
  | some i => simp only [normalLayers, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- Every public layer has nonnegative length and strictly positive conductivity. -/
public theorem normalLayers_valid {M : ℕ} (label : Option (Fin M)) :
    ∀ L ∈ normalLayers label, 0 ≤ L.length ∧ 0 < L.conductivity := by
  cases label with
  | none =>
    intro L h
    simp only [normalLayers, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> norm_num
  | some i =>
    intro L h
    obtain ⟨hu, huv⟩ := low_bounds i
    have hw := width_pos i
    simp only [normalLayers, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      constructor <;> dsimp <;> linarith only [hu, huv, hw]

/-- Propagate value and flux divided by the tangential frequency. The
forcing coefficients describe the affine source alpha times q minus beta. -/
@[expose] public noncomputable def normalLayerFlow (κ α β q x : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let t := (α*q-β)/(κ^2*q)
  let C := Real.cosh (κ*x)
  let S := Real.sinh (κ*x)
  (t+C*(s.1-t)+S*s.2/q, q*S*(s.1-t)+C*s.2)

/-- The initial state is recovered at zero displacement. -/
public theorem normalLayerFlow_zero (κ α β q : ℝ) (s : ℝ × ℝ) :
    normalLayerFlow κ α β q 0 s = s := by
  ext <;> simp [normalLayerFlow]

/-- The derivative of value is the flux divided by the conductivity. -/
public theorem normalLayerFlow_value_deriv (κ α β q x : ℝ) (s : ℝ × ℝ) (hq : q ≠ 0) :
    HasDerivAt (fun y => (normalLayerFlow κ α β q y s).1)
      (κ * (normalLayerFlow κ α β q x s).2 / q) x := by
  let t := (α*q-β)/(κ^2*q)
  have ha := (hasDerivAt_id x).const_mul κ
  have hc := (Real.hasDerivAt_cosh (κ*x)).comp x ha
  have hs := (Real.hasDerivAt_sinh (κ*x)).comp x ha
  have hd := ((hc.mul_const (s.1-t)).const_add t).add ((hs.mul_const s.2).div_const q)
  convert hd using 1
  · rfl
  · simp only [normalLayerFlow, t]
    field_simp [hq]

/-- The derivative of the physical flux is its pointwise force balance. -/
public theorem normalLayerFlow_flux_deriv (κ α β q x : ℝ) (s : ℝ × ℝ)
    (hκ : κ ≠ 0) (hq : q ≠ 0) :
    HasDerivAt (fun y => κ * (normalLayerFlow κ α β q y s).2)
      (κ^2*q*(normalLayerFlow κ α β q x s).1 - (α*q-β)) x := by
  let t := (α*q-β)/(κ^2*q)
  have ha := (hasDerivAt_id x).const_mul κ
  have hc := (Real.hasDerivAt_cosh (κ*x)).comp x ha
  have hs := (Real.hasDerivAt_sinh (κ*x)).comp x ha
  have hd := (((hs.const_mul q).mul_const (s.1-t)).add (hc.mul_const s.2)).const_mul κ
  convert hd using 1
  · rfl
  · simp only [normalLayerFlow, t]
    field_simp [hq,hκ]
    ring

/-- The homogeneous end map is the linear part of the forced layer flow. -/
public theorem normalLayerFlow_affine (κ α β q x a : ℝ) (u v : ℝ × ℝ) :
    normalLayerFlow κ α β q x (u+a • v) =
      normalLayerFlow κ α β q x u + a • normalLayerFlow κ 0 0 q x v := by
  apply Prod.ext <;> simp [normalLayerFlow, div_eq_mul_inv] <;> ring

/-- Transfer across all public layers in their spatial order. -/
@[expose] public noncomputable def normalStackEnd (κ α β : ℝ) (layers : List NormalLayer)
    (s : ℝ × ℝ) : ℝ × ℝ :=
  layers.foldl (fun st L => normalLayerFlow κ α β L.conductivity L.length st) s

/-- Composition preserves the affine split into forcing and homogeneous response. -/
public theorem normalStackEnd_affine (κ α β a : ℝ) (layers : List NormalLayer) (u v : ℝ × ℝ) :
    normalStackEnd κ α β layers (u+a • v) =
      normalStackEnd κ α β layers u + a • normalStackEnd κ 0 0 layers v := by
  induction layers generalizing u v with
  | nil => rfl
  | cons L rest ih =>
    simp only [normalStackEnd, List.foldl_cons]
    rw [normalLayerFlow_affine]
    exact ih _ _

/-- A nonnegative homogeneous state stays in the positive cone. A positive
length strictly increases the flux when the starting value is positive. -/
private theorem normalLayer_homogeneous_pos (κ : ℝ) (L : NormalLayer) (s : ℝ × ℝ)
    (hκ : 0 < κ) (hL : 0 ≤ L.length ∧ 0 < L.conductivity) (hv : 0 < s.1) (hs : 0 ≤ s.2) :
    0 < (normalLayerFlow κ 0 0 L.conductivity L.length s).1 ∧
      s.2 ≤ (normalLayerFlow κ 0 0 L.conductivity L.length s).2 ∧
      (0 < L.length → 0 < (normalLayerFlow κ 0 0 L.conductivity L.length s).2) := by
  have hC := Real.one_le_cosh (κ * L.length)
  have hS := Real.sinh_nonneg_iff.mpr (mul_nonneg hκ.le hL.1)
  have hC0 : 0 < Real.cosh (κ * L.length) := by linarith
  have hCv := mul_pos hC0 hv
  have hSw := div_nonneg (mul_nonneg hS hs) hL.2.le
  have hqSv := mul_nonneg (mul_nonneg hL.2.le hS) hv.le
  have hCw := mul_le_mul_of_nonneg_right hC hs
  simp only [normalLayerFlow, zero_mul, sub_zero, zero_div, zero_add ]
  refine ⟨add_pos_of_pos_of_nonneg hCv hSw, ?_, ?_⟩
  · linarith only [hCw,hqSv]
  · intro hl
    have hsp := Real.sinh_pos_iff.mpr (mul_pos hκ hl)
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hL.2 hsp) hv) (mul_nonneg hC0.le hs)

/-- Positive initial value and nonnegative flux give positive terminal flux
if the flux starts positive or the stack contains positive length. -/
private theorem normalStack_homogeneous_pos (κ : ℝ) (layers : List NormalLayer) (s : ℝ × ℝ)
    (hκ : 0 < κ) (hvalid : ∀ L ∈ layers, 0 ≤ L.length ∧ 0 < L.conductivity)
    (hv : 0 < s.1) (hs : 0 ≤ s.2)
    (hpos : 0 < s.2 ∨ 0 < (layers.map NormalLayer.length).sum) :
    0 < (normalStackEnd κ 0 0 layers s).2 := by
  induction layers generalizing s with
  | nil =>
    rcases hpos with h | h
    · exact h
    · simp at h
  | cons L rest ih =>
    let t := normalLayerFlow κ 0 0 L.conductivity L.length s
    have hL := hvalid L List.mem_cons_self
    obtain ⟨ht₁,ht₂,ht₃⟩ := normalLayer_homogeneous_pos κ L s hκ hL hv hs
    change 0 < t.1 at ht₁
    change s.2 ≤ t.2 at ht₂
    change 0 < L.length → 0 < t.2 at ht₃
    have hnew : 0 < t.2 ∨ 0 < (rest.map NormalLayer.length).sum := by
      rcases hpos with h | h
      · exact Or.inl (h.trans_le ht₂)
      · simp only [List.map_cons, List.sum_cons] at h
        by_cases hzero : 0 < L.length
        · exact Or.inl (ht₃ hzero)
        · exact Or.inr (by linarith)
    exact ih t (fun l hl => hvalid l (List.mem_cons_of_mem _ hl)) ht₁ (hs.trans ht₂) hnew

/-- The zero-flux shooting initial value is determined by the public layers
and the exact affine forcing. -/
@[expose] public noncomputable def normalShootingValue (κ α β : ℝ) (layers : List NormalLayer) : ℝ :=
  -(normalStackEnd κ α β layers (0,0)).2 / (normalStackEnd κ 0 0 layers (1,0)).2

/-- The initial value determined by shooting has exactly zero flux at the
other end of the actual half reference cell. -/
public theorem normalLayers_end_flux_zero {M : ℕ} (label : Option (Fin M))
    (κ α β : ℝ) (hκ : 0 < κ) :
    (normalStackEnd κ α β (normalLayers label)
      (normalShootingValue κ α β (normalLayers label), 0)).2 = 0 := by
  let L := normalLayers label
  let x := normalShootingValue κ α β L
  have hL : 0 < (L.map NormalLayer.length).sum := by
    dsimp only [L]
    rw [normalLayers_length]
    norm_num
  have hv : 0 < (normalStackEnd κ 0 0 L (1,0)).2 :=
    normalStack_homogeneous_pos κ L (1,0) hκ (normalLayers_valid label) (by norm_num)
      (by norm_num) (Or.inr hL)
  have hx : (x, (0 : ℝ)) = ((0,0) : ℝ × ℝ) + x • ((1,0) : ℝ × ℝ) := by simp
  change (normalStackEnd κ α β L (x,0)).2 = 0
  rw [hx, normalStackEnd_affine]
  change (normalStackEnd κ α β L (0,0)).2 + x * (normalStackEnd κ 0 0 L (1,0)).2 = 0
  unfold x normalShootingValue
  rw [div_mul_cancel₀ _ hv.ne', add_neg_cancel]

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

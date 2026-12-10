module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Product Bloch cells with a public common static speed

All integrals use Lebesgue measure on a full representative period. Endpoint
conventions identify the same periodic coefficient almost everywhere.
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- Lebesgue measure restricted to one period of either cell coordinate. -/
@[expose] public noncomputable def cellMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))

instance : IsFiniteMeasure cellMeasure := by
  constructor
  unfold cellMeasure
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

/-- Indicator of a half-open material interval, represented as a real profile. -/
@[expose] public noncomputable def strip (l r : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Ioc l r) (fun _ => 1)

private theorem strip_integrable (l r : ℝ) : Integrable (strip l r) cellMeasure :=
  (integrable_const (1 : ℝ)).indicator measurableSet_Ioc

private theorem strip_integral (l r : ℝ) (hl : -(1 / 2 : ℝ) ≤ l) (hr : r ≤ 1 / 2)
    (hlr : l ≤ r) : (∫ x, strip l r x ∂cellMeasure) = r - l := by
  change (∫ x, (Set.Ioc l r).indicator (1 : ℝ → ℝ) x ∂cellMeasure) = _
  rw [integral_indicator_one measurableSet_Ioc, Measure.real, cellMeasure,
    Measure.restrict_apply measurableSet_Ioc]
  have hsub : Set.Ioc l r ⊆ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) :=
    fun _ hx => ⟨hl.trans_lt hx.1, hx.2.trans hr⟩
  rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]

private theorem const_cell (v : ℝ) : (∫ _ : ℝ, v ∂cellMeasure) = v := by
  rw [integral_const, Measure.real, cellMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

/-- Tangential factor of the full two-dimensional material. -/
@[expose] public noncomputable def tangentialProfile (x : ℝ) : ℝ :=
  if x ∈ Set.Ioc (-(1 / 4 : ℝ)) (1 / 4) then 1 else 4097 / 4096

/-- Lower endpoint of the exchange in the low-conductivity part of the positive half-cell. -/
@[expose] public noncomputable def lowStart {M : ℕ} (i : Fin M) : ℝ :=
  1 / 16 + (i : ℝ) / (16 * (M : ℝ))

/-- Width of each exchanged interval. -/
@[expose] public noncomputable def exchangeWidth (M : ℕ) : ℝ :=
  1 / (16 * (M : ℝ))

private theorem exchange_bounds {M : ℕ} (i : Fin M) :
    1 / 16 ≤ lowStart i ∧ lowStart i + exchangeWidth M ≤ 1 / 8 ∧
    0 ≤ exchangeWidth M := by
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hi : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i.isLt
  unfold lowStart exchangeWidth
  refine ⟨le_add_of_nonneg_right (by positivity), ?_, by positivity⟩
  rw [add_assoc, ← add_div]
  have h := (div_le_iff₀ (show 0 < (16 : ℝ) * M by positivity)).2
    (show (i : ℝ) + 1 ≤ (1 / 16 : ℝ) * (16 * (M : ℝ)) by linarith only [hi])
  linarith only [h]

/-- The empty or single-exchange normal profile, on the whole period. -/
@[expose] public noncomputable def normalProfile {M : ℕ} (label : Option (Fin M))
    (y : ℝ) : ℝ :=
  let empty := 2 - strip (-(1 / 4)) (1 / 4) y
  match label with
  | none => empty
  | some i =>
    let u := lowStart i
    let h := exchangeWidth M
    let v := u + 3 / 8
    empty + strip u (u + h) y + strip (-u - h) (-u) y -
      strip v (v + h) y - strip (-v - h) (-v) y

/-- Every label has the same normal average, with exact cancellation of all
four exchanged interval lengths. -/
public theorem normalProfile_integral {M : ℕ} (label : Option (Fin M)) :
    (∫ y, normalProfile label y ∂cellMeasure) = 3 / 2 := by
  have hbase : (∫ y, (2 - strip (-(1 / 4)) (1 / 4) y) ∂cellMeasure) = 3 / 2 := by
    rw [integral_sub (integrable_const _) (strip_integrable _ _), const_cell,
      strip_integral _ _ (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  cases label with
  | none => exact hbase
  | some i =>
    obtain ⟨hu, huh, hh⟩ := exchange_bounds i
    let u := lowStart i
    let h := exchangeWidth M
    let v := u + 3 / 8
    let f := fun y => 2 - strip (-(1 / 4)) (1 / 4) y
    have hf : Integrable f cellMeasure := (integrable_const _).sub (strip_integrable _ _)
    have h₁ := strip_integrable u (u + h)
    have h₂ := strip_integrable (-u - h) (-u)
    have h₃ := strip_integrable v (v + h)
    have h₄ := strip_integrable (-v - h) (-v)
    change (∫ y, (f + strip u (u + h) + strip (-u - h) (-u) -
      strip v (v + h) - strip (-v - h) (-v)) y ∂cellMeasure) = _
    rw [integral_sub' (((hf.add h₁).add h₂).sub h₃) h₄, integral_sub' ((hf.add h₁).add h₂) h₃,
      integral_add' (hf.add h₁) h₂, integral_add' hf h₁]
    change (∫ y, f y ∂cellMeasure) + _ + _ - _ - _ = _
    rw [show (∫ y, f y ∂cellMeasure) = 3 / 2 from hbase]
    have hU : 1 / 16 ≤ u := hu
    have hUH : u + h ≤ 1 / 8 := huh
    have hH : 0 ≤ h := hh
    have hV : v = u + 3 / 8 := rfl
    rw [strip_integral u (u + h) (by linarith) (by linarith) (by linarith),
      strip_integral (-u - h) (-u) (by linarith) (by linarith) (by linarith),
      strip_integral v (v + h) (by linarith) (by linarith) (by linarith),
      strip_integral (-v - h) (-v) (by linarith) (by linarith) (by linarith)]
    ring

/-- The mean of the actual reciprocal tangential conductivity. -/
public theorem tangentialProfile_inverse_integral :
    (∫ x, (tangentialProfile x)⁻¹ ∂cellMeasure) = 8193 / 8194 := by
  have hp : (fun x => (tangentialProfile x)⁻¹) =
      fun x => 4096 / 4097 + (1 / 4097 : ℝ) * strip (-(1 / 4)) (1 / 4) x := by
    funext x
    by_cases hx : x ∈ Set.Ioc (-(1 / 4 : ℝ)) (1 / 4) <;>
      norm_num [tangentialProfile, strip, Set.indicator, hx]
  rw [hp, integral_add (integrable_const _) ((strip_integrable _ _).const_mul _),
    const_cell, integral_const_mul, strip_integral _ _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- The actual reciprocal profile is integrable over the period. -/
public theorem tangentialInverse_integrable : Integrable (fun x => (tangentialProfile x)⁻¹) cellMeasure := by
  have hp : (fun x => (tangentialProfile x)⁻¹) =
      fun x => 4096 / 4097 + (1 / 4097 : ℝ) * strip (-(1 / 4)) (1 / 4) x := by
    funext x
    by_cases hx : x ∈ Set.Ioc (-(1 / 4 : ℝ)) (1 / 4) <;>
      norm_num [tangentialProfile, strip, Set.indicator, hx]
  rw [hp]
  exact (integrable_const _).add ((strip_integrable _ _).const_mul _)

/-- The corrected tangential gradient used in the product cell. -/
@[expose] public noncomputable def correctedGradient (x : ℝ) : ℝ :=
  (8194 / 8193 : ℝ) * (tangentialProfile x)⁻¹ - 1

/-- The corrected derivative has zero circulation, as required for periodicity. -/
public theorem correctedGradient_zero_mean : (∫ x, correctedGradient x ∂cellMeasure) = 0 := by
  unfold correctedGradient
  rw [integral_sub (tangentialInverse_integrable.const_mul _) (integrable_const _),
    integral_const_mul, tangentialProfile_inverse_integral, const_cell]
  norm_num

private theorem tangential_positive (x : ℝ) : 0 < tangentialProfile x := by
  unfold tangentialProfile
  split <;> norm_num

/-- The corrected gradient minimizes the static variational energy on each
normal slice. Periodic trial gradients have zero tangential mean. -/
public theorem static_slice_lower (q : ℝ) (hq : 0 ≤ q) (tangent normal : ℝ → ℝ)
    (ht : Integrable tangent cellMeasure) (hmean : (∫ x, tangent x ∂cellMeasure) = 0)
    (henergy : Integrable (fun x => tangentialProfile x * q *
      ((1 + tangent x)^2 + (normal x)^2)) cellMeasure) :
    (8194 / 8193 : ℝ) * q ≤
      ∫ x, tangentialProfile x * q * ((1 + tangent x)^2 + (normal x)^2) ∂cellMeasure := by
  let m : ℝ := 8194 / 8193
  let linear := fun x => (2 * m * q) * (1 + tangent x) - (m^2 * q) * (tangentialProfile x)⁻¹
  have hI : Integrable linear cellMeasure :=
    (((integrable_const _).add ht).const_mul _).sub (tangentialInverse_integrable.const_mul _)
  have hpoint (x : ℝ) : linear x ≤ tangentialProfile x * q *
      ((1 + tangent x)^2 + (normal x)^2) := by
    let p := tangentialProfile x
    have hp : 0 < p := tangential_positive x
    have hc : 0 ≤ p * q * ((1 + tangent x - m / p)^2 + (normal x)^2) := by positivity
    have he : p * q * ((1 + tangent x)^2 + (normal x)^2) - linear x =
        p * q * ((1 + tangent x - m / p)^2 + (normal x)^2) := by
      change p * q * ((1 + tangent x)^2 + (normal x)^2) -
        (2 * m * q * (1 + tangent x) - m^2 * q * p⁻¹) = _
      field_simp [hp.ne']
      ring
    apply sub_nonneg.mp
    change 0 ≤ p * q * ((1 + tangent x)^2 + (normal x)^2) - linear x
    rw [he]
    exact hc
  have hv : (∫ x, linear x ∂cellMeasure) = m * q := by
    let f := fun x => 1 + tangent x
    have hf : Integrable f cellMeasure := (integrable_const _).add ht
    have hmean' : (∫ x, f x ∂cellMeasure) = 1 := by
      unfold f
      rw [integral_add (integrable_const _) ht, const_cell, hmean, add_zero]
    change (∫ x, (2 * m * q) * f x - (m^2 * q) * (tangentialProfile x)⁻¹ ∂cellMeasure) = _
    rw [integral_sub (hf.const_mul _) (tangentialInverse_integrable.const_mul _),
      integral_const_mul, integral_const_mul, hmean', tangentialProfile_inverse_integral]
    dsimp [m]
    ring
  rw [← hv]
  exact integral_mono hI henergy hpoint

/-- The actual corrected gradient attains the slice bound. -/
public theorem static_slice_attained (q : ℝ) :
    (∫ x, tangentialProfile x * q * (1 + correctedGradient x)^2 ∂cellMeasure) =
      (8194 / 8193 : ℝ) * q := by
  let m : ℝ := 8194 / 8193
  have he : (fun x => tangentialProfile x * q * (1 + correctedGradient x)^2) =
      fun x => (m^2 * q) * (tangentialProfile x)⁻¹ := by
    funext x
    let p := tangentialProfile x
    have hp : p ≠ 0 := (tangential_positive x).ne'
    change p * q * (1 + (m * p⁻¹ - 1))^2 = (m^2 * q) * p⁻¹
    field_simp [hp]
    ring
  rw [he, integral_const_mul, tangentialProfile_inverse_integral]
  dsimp [m]
  ring

/-- Continuous piecewise-affine periodic corrector on a representative period. -/
@[expose] public noncomputable def cellCorrector (x : ℝ) : ℝ :=
  (2 * 4096 / 8193 - 1) * x +
    (2 / 8193 : ℝ) * max (-(1 / 4)) (min (1 / 4) x)

/-- The corrector is continuous across both interfaces and the period seam. -/
public theorem cellCorrector_seam :
    cellCorrector (-(1 / 2)) = 0 ∧ cellCorrector (1 / 2) = 0 := by
  norm_num [cellCorrector, min_def, max_def]

/-- The squared static speed obtained by the periodic conductivity corrector. -/
@[expose] public noncomputable def staticSpeedSquared {M : ℕ} (label : Option (Fin M)) : ℝ :=
  (∫ y, normalProfile label y ∂cellMeasure) /
    (∫ x, (tangentialProfile x)⁻¹ ∂cellMeasure)

/-- The continuous product cells yield one public value for every label. -/
public theorem staticSpeedSquared_common {M : ℕ} (label : Option (Fin M)) :
    staticSpeedSquared label = 4097 / 2731 := by
  rw [staticSpeedSquared, normalProfile_integral, tangentialProfile_inverse_integral]
  norm_num

/-- The L1 difference of the marked and empty normal profiles is at most
the sum of the four exchanged strip lengths. -/
public theorem normalProfile_mark_mass {M : ℕ} (i : Fin M) :
    Integrable (fun y => |normalProfile (some i) y - normalProfile (none : Option (Fin M)) y|)
      cellMeasure ∧
    (∫ y, |normalProfile (some i) y - normalProfile (none : Option (Fin M)) y| ∂cellMeasure) ≤
      4 * exchangeWidth M := by
  let u := lowStart i
  let h := exchangeWidth M
  let v := u + 3 / 8
  let U := strip u (u + h)
  let U' := strip (-u - h) (-u)
  let V := strip v (v + h)
  let V' := strip (-v - h) (-v)
  have hU : Integrable U cellMeasure := strip_integrable _ _
  have hU' : Integrable U' cellMeasure := strip_integrable _ _
  have hV : Integrable V cellMeasure := strip_integrable _ _
  have hV' : Integrable V' cellMeasure := strip_integrable _ _
  have hd : (fun y => normalProfile (some i) y - normalProfile (none : Option (Fin M)) y) =
      U + U' - V - V' := by
    funext y
    change (2 - strip (-(1 / 4)) (1 / 4) y + U y + U' y - V y - V' y) -
      (2 - strip (-(1 / 4)) (1 / 4) y) = U y + U' y - V y - V' y
    ring
  have hInt : Integrable (fun y => |normalProfile (some i) y -
      normalProfile (none : Option (Fin M)) y|) cellMeasure := by
    change Integrable (fun y => |(fun x => normalProfile (some i) x - normalProfile (none : Option (Fin M)) x) y|) cellMeasure
    rw [hd]
    simpa only [Real.norm_eq_abs] using (((hU.add hU').sub hV).sub hV').norm
  refine ⟨hInt, ?_⟩
  have hpos (l r x : ℝ) : 0 ≤ strip l r x :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hpoint (y : ℝ) : |normalProfile (some i) y - normalProfile (none : Option (Fin M)) y| ≤
      ((U + U') + V + V') y := by
    rw [show normalProfile (some i) y - normalProfile (none : Option (Fin M)) y =
      (U + U' - V - V') y from congrFun hd y]
    change |(U y + U' y) - V y - V' y| ≤ U y + U' y + V y + V' y
    rw [sub_sub]
    have ht := abs_sub_le (U y + U' y) 0 (V y + V' y)
    rw [sub_zero, zero_sub, abs_neg,
      abs_of_nonneg (add_nonneg (hpos u (u + h) y) (hpos (-u-h) (-u) y)),
      abs_of_nonneg (add_nonneg (hpos v (v + h) y) (hpos (-v-h) (-v) y))] at ht
    linarith only [ht]
  have hb := integral_mono hInt (((hU.add hU').add hV).add hV') hpoint
  refine hb.trans ?_
  rw [integral_add' ((hU.add hU').add hV) hV', integral_add' (hU.add hU') hV, integral_add' hU hU']
  obtain ⟨hu, huh, hh⟩ := exchange_bounds i
  have hu' : 1 / 16 ≤ u := hu
  have huh' : u + h ≤ 1 / 8 := huh
  have hh' : 0 ≤ h := hh
  have hv : v = u + 3 / 8 := rfl
  change (∫ y, strip u (u + h) y ∂cellMeasure) +
    (∫ y, strip (-u-h) (-u) y ∂cellMeasure) +
    (∫ y, strip v (v + h) y ∂cellMeasure) +
    (∫ y, strip (-v-h) (-v) y ∂cellMeasure) ≤ 4 * h
  rw [strip_integral u (u + h) (by linarith) (by linarith) (by linarith),
    strip_integral (-u - h) (-u) (by linarith) (by linarith) (by linarith),
    strip_integral v (v + h) (by linarith) (by linarith) (by linarith),
    strip_integral (-v - h) (-v) (by linarith) (by linarith) (by linarith)]
  linarith

private theorem strip_bounds (l r x : ℝ) : 0 ≤ strip l r x ∧ strip l r x ≤ 1 := by
  by_cases h : x ∈ Set.Ioc l r <;> norm_num [strip, Set.indicator, h]

/-- The bounded piecewise-constant normal profile is integrable on a period. -/
public theorem normalProfile_integrable {M : ℕ} (label : Option (Fin M)) :
    Integrable (normalProfile label) cellMeasure := by
  let f := fun y => 2 - strip (-(1 / 4)) (1 / 4) y
  have hf : Integrable f cellMeasure := (integrable_const _).sub (strip_integrable _ _)
  cases label with
  | none => exact hf
  | some i =>
    let u := lowStart i
    let h := exchangeWidth M
    let v := u + 3 / 8
    change Integrable (f + strip u (u + h) + strip (-u - h) (-u) -
      strip v (v + h) - strip (-v - h) (-v)) cellMeasure
    exact ((((hf.add (strip_integrable _ _)).add (strip_integrable _ _)).sub
      (strip_integrable _ _)).sub (strip_integrable _ _))

/-- The normal profile stays nonnegative, since the two upper exchanges
belong to opposite half-cells and each decreases the empty value by at most one. -/
public theorem normalProfile_nonnegative {M : ℕ} (label : Option (Fin M)) (y : ℝ) :
    0 ≤ normalProfile label y := by
  have hbase : 1 ≤ 2 - strip (-(1 / 4)) (1 / 4) y := by
    linarith only [(strip_bounds (-(1 / 4)) (1 / 4) y).2]
  cases label with
  | none =>
    change 0 ≤ 2 - strip (-(1 / 4)) (1 / 4) y
    linarith only [hbase]
  | some i =>
    let u := lowStart i
    let h := exchangeWidth M
    let v := u + 3 / 8
    have hu : 1 / 16 ≤ u := (exchange_bounds i).1
    have hv : 0 < v := by unfold v; linarith only [hu]
    have high : strip v (v + h) y + strip (-v - h) (-v) y ≤ 1 := by
      by_cases hp : y ∈ Set.Ioc v (v + h)
      · have hn : y ∉ Set.Ioc (-v - h) (-v) := fun hn => by linarith only [hv, hp.1, hn.2]
        norm_num [strip, Set.indicator, hp, hn]
      · have hz : strip v (v + h) y = 0 := by simp [strip, Set.indicator, hp]
        rw [hz, zero_add]
        exact (strip_bounds _ _ _).2
    change 0 ≤ (2 - strip (-(1 / 4)) (1 / 4) y) + strip u (u + h) y +
      strip (-u - h) (-u) y - strip v (v + h) y - strip (-v - h) (-v) y
    linarith only [hbase, high, (strip_bounds u (u + h) y).1, (strip_bounds (-u-h) (-u) y).1]

/-- The physical static energy on the whole two-dimensional product cell.
The first argument of each gradient component is the normal coordinate. -/
@[expose] public noncomputable def staticCellEnergy {M : ℕ} (label : Option (Fin M))
    (tangent normal : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y, (∫ x, tangentialProfile x * normalProfile label y *
    ((1 + tangent y x)^2 + (normal y x)^2) ∂cellMeasure) ∂cellMeasure

/-- Every periodic trial gradient of finite energy satisfies the two-dimensional
static bound. The explicit tangential corrector attains it simultaneously for
all material labels. -/
public theorem staticCell_variational {M : ℕ} (label : Option (Fin M))
    (tangent normal : ℝ → ℝ → ℝ)
    (hSlices : ∀ᵐ y ∂cellMeasure, Integrable (tangent y) cellMeasure ∧
      (∫ x, tangent y x ∂cellMeasure) = 0 ∧
      Integrable (fun x => tangentialProfile x * normalProfile label y *
        ((1 + tangent y x)^2 + (normal y x)^2)) cellMeasure)
    (hEnergy : Integrable (fun y => ∫ x, tangentialProfile x * normalProfile label y *
        ((1 + tangent y x)^2 + (normal y x)^2) ∂cellMeasure) cellMeasure) :
    staticSpeedSquared label ≤ staticCellEnergy label tangent normal ∧
    staticCellEnergy label (fun _ => correctedGradient) (fun _ _ => 0) = staticSpeedSquared label := by
  have hval : (∫ y, (8194 / 8193 : ℝ) * normalProfile label y ∂cellMeasure) =
      staticSpeedSquared label := by
    rw [integral_const_mul, normalProfile_integral, staticSpeedSquared_common]
    norm_num
  constructor
  · rw [← hval]
    apply integral_mono_ae ((normalProfile_integrable label).const_mul _) hEnergy
    filter_upwards [hSlices] with y hy
    exact static_slice_lower (normalProfile label y) (normalProfile_nonnegative label y)
      (tangent y) (normal y) hy.1 hy.2.1 hy.2.2
  · rw [← hval, staticCellEnergy]
    apply integral_congr_ae
    filter_upwards with y
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    exact static_slice_attained (normalProfile label y)

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

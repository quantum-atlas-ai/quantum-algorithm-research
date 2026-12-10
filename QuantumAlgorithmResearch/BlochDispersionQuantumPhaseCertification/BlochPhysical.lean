module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochCertificate
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!

# Material-indexed Bloch energy and normal mode tests
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open scoped BigOperators

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- A normalized periodic Bloch trial field in the unshifted gauge.
The two partial derivatives are the derivatives of the corresponding
absolutely continuous slices of the same function. -/
public structure PeriodicBlochTrial where
  value : ℝ → ℝ → ℂ
  tangent : ℝ → ℝ → ℂ
  normal : ℝ → ℝ → ℂ
  tangentSlice : ∀ᵐ y ∂cellMeasure, ∃ slice : PeriodicLineField ℂ,
    slice.value = value y ∧ slice.derivative = tangent y
  normalSlice : ∀ᵐ x ∂cellMeasure, ∃ slice : PeriodicLineField ℂ,
    slice.value = (fun y => value y x) ∧ slice.derivative = (fun y => normal y x)
  valueL2 : MemLp (fun p : ℝ × ℝ => value p.1 p.2) 2 (cellMeasure.prod cellMeasure)
  tangentL2 : MemLp (fun p : ℝ × ℝ => tangent p.1 p.2) 2 (cellMeasure.prod cellMeasure)
  normalL2 : MemLp (fun p : ℝ × ℝ => normal p.1 p.2) 2 (cellMeasure.prod cellMeasure)
  unitMass : ∫ p : ℝ × ℝ, ‖value p.1 p.2‖^2 ∂(cellMeasure.prod cellMeasure) = 1

/-- The physical shifted Dirichlet form on the periodic reference cell. -/
@[expose] public noncomputable def materialBlochForm {M : ℕ} (label : Option (Fin M))
    (θ : ℝ) (u : PeriodicBlochTrial) : ℝ :=
  ∫ p : ℝ × ℝ, tangentialProfile p.2 * normalProfile label p.1 *
    (‖u.tangent p.1 p.2 + (θ : ℂ) * Complex.I * u.value p.1 p.2‖^2 +
      ‖u.normal p.1 p.2‖^2) ∂(cellMeasure.prod cellMeasure)

/-- The lowest energy is the infimum over unit-mass physical trial fields,
with the same coefficient used by the raw material read. -/
@[expose] public noncomputable def materialLowest {M : ℕ} (label : Option (Fin M)) (θ : ℝ) : ℝ :=
  ⨅ u : PeriodicBlochTrial, materialBlochForm label θ u

/-- The constant function is an admissible periodic line test. -/
@[expose] public noncomputable def periodicConstant (a : ℝ) : PeriodicLineField ℝ := by
  haveI : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  exact ⟨fun _ => a, fun _ => 0, memLp_const a, memLp_const 0,
    by intro y hy; simp, rfl⟩

/-- The reference period has unit Lebesgue measure. -/
private theorem real_cellMass : cellMeasure.real Set.univ = 1 := by
  rw [Measure.real, cellMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

/-- The first-mode physical source has strictly positive mean for every
material, so the zero trial cannot solve the first forced equation. -/
public theorem firstMode_source_mean {M : ℕ} (label : Option (Fin M)) :
    0 < modeEnergy (modeAlpha 1) (modeBeta 1) (normalProfile label) (fun _ => 1) := by
  have : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  unfold modeEnergy
  simp only [modeSource, mul_one]
  rw [integral_sub ((normalProfile_integrable label).const_mul _) (integrable_const _),
    integral_const_mul, normalProfile_integral, integral_const, real_cellMass, one_smul]
  have hκ : modeKappa 1 = 2 * Real.pi := by norm_num [modeKappa]
  have hF : modeFactor 1 = 2 * Real.sqrt (4097 / 8193) := by
    rw [modeFactor, hκ, show (2 * Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
  have hk : 0 < modeKappa 1 := by rw [hκ]; positivity
  have hf : 0 < modeFactor 1 := by rw [hF]; positivity
  unfold modeAlpha modeBeta
  apply (sub_pos.mpr ?_)
  have hdiv : (6 / 8193 : ℝ) * modeFactor 1 / modeKappa 1 <
      ((8 / 8193 : ℝ) * modeFactor 1 * (3 / 2)) / modeKappa 1 := by
    apply div_lt_div_of_pos_right _ hk
    linarith only [hf]
  convert hdiv using 1
  ring

/-- Even with completely unrestricted derivative data, a zero-valued first
mode fails the weak equation on the constant test. -/
public theorem firstMode_zero_rejected {M : ℕ} (label : Option (Fin M)) (v : PeriodicLineField ℝ)
    (hv : v.value = fun _ => 0) : ¬ NormalModeEquation label 1 v := by
  intro weak
  have h := weak (periodicConstant 1)
  change modeEnergy (modeAlpha 1) (modeBeta 1) (normalProfile label) (fun _ => 1) =
    ∫ y, normalProfile label y * modeCross (modeKappa 1)
      v.value (fun _ => 1) v.derivative (fun _ => 0) y ∂cellMeasure at h
  simp only [modeCross, hv, zero_mul, mul_zero, add_zero, integral_zero] at h
  exact (ne_of_gt (firstMode_source_mean label)) h

/-- The empty normal profile is one on the central arc. -/
public theorem normalEmpty_low (M : ℕ) {y : ℝ} (hy : y ∈ Set.Ioc (-(1 / 4 : ℝ)) (1 / 4)) :
    normalProfile (none : Option (Fin M)) y = 1 := by
  norm_num [normalProfile, strip, Set.indicator, hy]

/-- The empty normal profile is two on the upper outer arc. -/
public theorem normalEmpty_high (M : ℕ) {y : ℝ} (hy : (1 : ℝ) / 4 < y) :
    normalProfile (none : Option (Fin M)) y = 2 := by
  have h : y ∉ Set.Ioc (-(1 / 4 : ℝ)) (1 / 4) := fun h => (not_le_of_gt hy) h.2
  norm_num [normalProfile, strip, Set.indicator, h]

/-- The empty primitive on the low positive quarter. -/
public theorem empty_primitive_low (M : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    (∫ t in (0 : ℝ)..y, normalProfile (none : Option (Fin M)) t - 3 / 2) = -y / 2 := by
  rw [intervalIntegral.integral_congr (g := fun _ => -(1 / 2 : ℝ)), intervalIntegral.integral_const]
  · simp only [sub_zero, smul_eq_mul]
    ring
  · intro t ht
    rw [Set.uIcc_of_le hy] at ht
    change normalProfile (none : Option (Fin M)) t - 3 / 2 = -(1 / 2)
    rw [normalEmpty_low M ⟨by linarith only [ht.1], ht.2.trans hy'⟩]
    norm_num

/-- The empty primitive on the high positive quarter. -/
public theorem empty_primitive_high (M : ℕ) {y : ℝ} (hy : 1 / 4 ≤ y) :
    (∫ t in (0 : ℝ)..y, normalProfile (none : Option (Fin M)) t - 3 / 2) = y / 2 - 1 / 4 := by
  let f := fun t => normalProfile (none : Option (Fin M)) t - 3 / 2
  have hl : Set.EqOn f (fun _ => -(1 / 2 : ℝ)) (Set.uIoc 0 (1 / 4)) := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at ht
    unfold f
    rw [normalEmpty_low M ⟨by linarith only [ht.1], ht.2⟩]
    norm_num
  have hh : Set.EqOn f (fun _ => (1 / 2 : ℝ)) (Set.uIoc (1 / 4) y) := by
    intro t ht
    rw [Set.uIoc_of_le hy] at ht
    unfold f
    rw [normalEmpty_high M ht.1]
    norm_num
  have hal : IntervalIntegrable f volume 0 (1 / 4) := (intervalIntegrable_const).congr hl.symm
  have hah : IntervalIntegrable f volume (1 / 4) y := (intervalIntegrable_const).congr hh.symm
  change (∫ t in (0 : ℝ)..y, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hal hah,
    empty_primitive_low M (by norm_num : (0 : ℝ) ≤ 1 / 4) (le_refl _),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hh),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The actual empty material contributes a strictly positive zero mode.
The lower bound uses just the low-conductivity quarter of the cell. -/
public theorem empty_zeroModeEnergy_pos (M : ℕ) :
    0 < zeroModeEnergy (none : Option (Fin M)) := by
  let f := fun y => (∫ t in (0 : ℝ)..y, normalProfile (none : Option (Fin M)) t - 3 / 2)^2 /
    normalProfile (none : Option (Fin M)) y
  let lo : ℝ → ℝ := fun y => y^2 / 4
  let hi : ℝ → ℝ := fun y => (y / 2 - 1 / 4)^2 / 2
  have h₁ : Set.EqOn f lo (Set.uIoc 0 (1 / 4)) := by
    intro y hy
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hy
    dsimp only [f, lo]
    rw [empty_primitive_low M hy.1.le hy.2, normalEmpty_low M ⟨by linarith only [hy.1], hy.2⟩]
    ring
  have h₂ : Set.EqOn f hi (Set.uIoc (1 / 4) (1 / 2)) := by
    intro y hy
    rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)] at hy
    dsimp only [f, hi]
    rw [empty_primitive_high M hy.1.le, normalEmpty_high M hy.1]
  have hl : IntervalIntegrable lo volume 0 (1 / 4) := (by unfold lo; fun_prop : Continuous lo).intervalIntegrable _ _
  have hh : IntervalIntegrable hi volume (1 / 4) (1 / 2) := (by unfold hi; fun_prop : Continuous hi).intervalIntegrable _ _
  change 0 < (2 * (8194 / 8193 : ℝ)^2 / (8193 / 8192)) * (∫ y in (0 : ℝ)..1 / 2, f y)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hl.congr h₁.symm) (hh.congr h₂.symm),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h₁),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h₂)]
  have hpos : 0 < ∫ y in (0 : ℝ)..1 / 4, lo y := by
    unfold lo
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
  have hnonneg : 0 ≤ ∫ y in (1 / 4 : ℝ)..1 / 2, hi y :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (by intro y; unfold hi; positivity)
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hpos hnonneg)

/-- The absolute baseline adds the physical empty zero mode to its
nonnegative positive-mode energy series. -/
@[expose] public noncomputable def physicalEmptyBaseline {M : ℕ}
    (modes : ℕ → PeriodicLineField ℝ) : ℝ :=
  zeroModeEnergy (none : Option (Fin M)) + ∑' j : ℕ,
    if 0 < j then modeEnergy (modeAlpha j) (modeBeta j)
      (normalProfile (none : Option (Fin M))) (modes j).value else 0

/-- A weak modal solution has nonnegative energy, by its own periodic
energy test on the fixed coefficient. -/
public theorem normalModeEnergy_nonneg {M : ℕ} (label : Option (Fin M))
    (j : ℕ) (v : PeriodicLineField ℝ) (weak : NormalModeEquation label j v) :
    0 ≤ modeEnergy (modeAlpha j) (modeBeta j) (normalProfile label) v.value := by
  rw [weak v]
  apply integral_nonneg
  intro y
  apply mul_nonneg (normalProfile_nonnegative label y)
  unfold modeCross
  rw [← sq, show modeKappa j ^ 2 * v.value y * v.value y = modeKappa j ^ 2 * (v.value y)^2 by ring]
  positivity

/-- The empty branch cannot have zero zero-angle Schur energy when it
consumes the absolute baseline from the physical weak solutions. -/
public theorem physicalEmptyBaseline_pos {M : ℕ} (modes : ℕ → PeriodicLineField ℝ)
    (weak : ∀ j : ℕ, 0 < j → NormalModeEquation (none : Option (Fin M)) j (modes j)) :
    0 < physicalEmptyBaseline (M := M) modes := by
  unfold physicalEmptyBaseline
  apply add_pos_of_pos_of_nonneg (empty_zeroModeEnergy_pos M)
  apply tsum_nonneg
  intro j
  split
  · rename_i hj
    exact normalModeEnergy_nonneg _ _ _ (weak j hj)
  · exact le_refl 0


/-- The constant unit trial is admissible and makes the variational
domain nonempty. -/
@[expose] public noncomputable def constantBlochTrial : PeriodicBlochTrial := by
  haveI hμ : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let S : PeriodicLineField ℂ :=
    ⟨fun _ => 1, fun _ => 0, memLp_const 1, memLp_const 0, by intro y hy; simp, rfl⟩
  refine ⟨fun _ _ => 1, fun _ _ => 0, fun _ _ => 0,
    ae_of_all _ (fun _ => ⟨S, rfl, rfl⟩), ae_of_all _ (fun _ => ⟨S, rfl, rfl⟩),
    memLp_const 1, memLp_const 0, memLp_const 0, ?_⟩
  simp only [norm_one, one_pow, integral_const, smul_eq_mul, mul_one]
  rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
  have hmass : cellMeasure Set.univ = 1 := by
    rw [cellMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  rw [hmass, one_mul, ENNReal.toReal_one]

/-- Every normalized trial has nonnegative shifted material energy. -/
public theorem materialBlochForm_nonneg {M : ℕ} (label : Option (Fin M))
    (θ : ℝ) (u : PeriodicBlochTrial) : 0 ≤ materialBlochForm label θ u := by
  unfold materialBlochForm
  apply integral_nonneg
  intro p
  have hpos : 0 ≤ tangentialProfile p.2 := by
    unfold tangentialProfile
    split <;> norm_num
  exact mul_nonneg (mul_nonneg hpos (normalProfile_nonnegative label p.1)) (by positivity)

/-- The physical lowest energy is nonnegative at every Bloch angle. -/
public theorem materialLowest_nonneg {M : ℕ} (label : Option (Fin M)) (θ : ℝ) :
    0 ≤ materialLowest label θ := by
  have : Nonempty PeriodicBlochTrial := ⟨constantBlochTrial⟩
  exact le_ciInf (materialBlochForm_nonneg label θ)

/-- At zero angle the physical lowest energy is attained by the constant
trial and is exactly zero. -/
public theorem materialLowest_zero_angle {M : ℕ} (label : Option (Fin M)) :
    materialLowest label 0 = 0 := by
  have hb : BddBelow (Set.range (materialBlochForm label 0)) :=
    ⟨0, fun _ ⟨u, h⟩ => h ▸ materialBlochForm_nonneg label 0 u⟩
  refine le_antisymm ((ciInf_le hb constantBlochTrial).trans ?_) (materialLowest_nonneg label 0)
  simp [materialBlochForm, constantBlochTrial]

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

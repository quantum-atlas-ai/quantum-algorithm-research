module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochHalfIntegral
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochLayerBinding
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# The actual weak normal zero mode
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

local notation "a" => (-(1/2 : ℝ))
local notation "b" => ((1/2 : ℝ))

private theorem ends : a ≤ b := by norm_num

private instance : IsProbabilityMeasure cellMeasure := by
  constructor
  unfold cellMeasure
  rw [Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num

private theorem normal_measurable {M : ℕ} (label : Option (Fin M)) : Measurable (normalProfile label) := by
  have strip_meas (l r : ℝ) : Measurable (strip l r) := measurable_const.indicator measurableSet_Ioc
  cases label with
  | none => unfold normalProfile; fun_prop
  | some i => unfold normalProfile; fun_prop

private theorem normal_ge_one {M : ℕ} (label : Option (Fin M)) (x : ℝ) : 1 ≤ normalProfile label x := by
  rcases normalProfile_binary label x with h | h <;> norm_num [h]

/-- The centered normal forcing projected against the normalized
constant tangential eigenfunction. -/
@[expose] public noncomputable def normalZeroSource {M : ℕ} (label : Option (Fin M)) (x : ℝ) : ℝ :=
  (8194/8193 : ℝ)/Real.sqrt (8193/8192) * (normalProfile label x-3/2)

private theorem zeroSource_measurable {M : ℕ} (label : Option (Fin M)) : Measurable (normalZeroSource label) :=
  measurable_const.mul ((normal_measurable label).sub_const _)

private theorem zeroSource_even {M : ℕ} (label : Option (Fin M)) :
    ∀ᵐ x ∂(volume : Measure ℝ), normalZeroSource label (-x) = normalZeroSource label x := by
  filter_upwards [normalProfile_reflect_ae label] with x hx
  unfold normalZeroSource
  rw [hx]

private theorem locally_integrable_of_norm_bound (f g : ℝ → ℝ) (h : Continuous g)
    (hf : Measurable f) (hg : ∀ x, ‖f x‖ ≤ ‖g x‖) : LocallyIntegrable f volume :=
  h.locallyIntegrable.mono hf.aestronglyMeasurable (ae_of_all _ hg)

private theorem zeroSource_bound {M : ℕ} (label : Option (Fin M)) (x : ℝ) :
    ‖normalZeroSource label x‖ ≤ 1 := by
  have hp : (1 : ℝ) ≤ Real.sqrt (8193/8192) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hq : |normalProfile label x-3/2| = 1/2 := by
    rcases normalProfile_binary label x with h | h <;> norm_num [h]
  rw [normalZeroSource,Real.norm_eq_abs,abs_mul,abs_div,hq,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h : |(8194/8193 : ℝ)|/Real.sqrt (8193/8192) ≤ 2 := by
    apply (div_le_iff₀ (by linarith only [hp])).2
    calc
      |(8194/8193 : ℝ)| ≤ 2 := by norm_num
      _ ≤ 2*Real.sqrt (8193/8192) := le_mul_of_one_le_right (by norm_num) hp
  linarith only [h]

public theorem normalZeroSource_memLp {M : ℕ} (label : Option (Fin M)) :
    MemLp (normalZeroSource label) 2 cellMeasure :=
  MemLp.of_bound (zeroSource_measurable label).aestronglyMeasurable 1
    (ae_of_all _ (zeroSource_bound label))

private theorem zeroSource_local {M : ℕ} (label : Option (Fin M)) : LocallyIntegrable (normalZeroSource label) volume := by
  apply locally_integrable_of_norm_bound _ (fun _ => (1 : ℝ)) continuous_const (zeroSource_measurable _)
  intro x
  simpa only [Real.norm_eq_abs,abs_one] using zeroSource_bound label x

private theorem local_interval {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (x y : ℝ) :
    IntervalIntegrable f volume x y :=
  intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

public theorem normalZeroSource_integral {M : ℕ} (label : Option (Fin M)) :
    (∫ x, normalZeroSource label x ∂cellMeasure) = 0 := by
  unfold normalZeroSource
  rw [integral_const_mul,integral_sub (normalProfile_integrable label) (integrable_const _),
    normalProfile_integral,integral_const,probReal_univ,one_smul,sub_self,mul_zero]

private theorem zeroSource_half {M : ℕ} (label : Option (Fin M)) :
    (∫ x in (0 : ℝ)..b, normalZeroSource label x) = 0 := by
  have h := normalZeroSource_integral label
  rw [cellIntegral_even _ (zeroSource_even label) (local_interval (zeroSource_local label) 0 b)] at h
  nlinarith only [h]

/-- The flux obtained by integrating the actual centered normal source
from the center of the cell. -/
@[expose] public noncomputable def normalZeroFluxValue {M : ℕ} (label : Option (Fin M)) (x : ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..x, normalZeroSource label t)

private theorem zeroFlux_odd {M : ℕ} (label : Option (Fin M)) (x : ℝ) :
    normalZeroFluxValue label (-x) = -normalZeroFluxValue label x := by
  have h : (∫ t in (0 : ℝ).. -x, normalZeroSource label t) =
      ∫ t in (0 : ℝ).. -x, normalZeroSource label (-t) := intervalIntegral.integral_congr_ae
    (by filter_upwards [zeroSource_even label] with x hx _ using hx.symm)
  unfold normalZeroFluxValue
  rw [h,intervalIntegral.integral_comp_neg,neg_neg,neg_zero,intervalIntegral.integral_symm]

private theorem zeroFlux_cont {M : ℕ} (label : Option (Fin M)) : Continuous (normalZeroFluxValue label) :=
  (intervalIntegral.continuous_primitive (local_interval (zeroSource_local label)) 0).neg

private noncomputable def zeroRate {M : ℕ} (label : Option (Fin M)) (x : ℝ) : ℝ :=
  normalZeroFluxValue label x / normalProfile label x

private theorem zeroRate_measurable {M : ℕ} (label : Option (Fin M)) : Measurable (zeroRate label) :=
  (zeroFlux_cont label).measurable.div (normal_measurable label)

private theorem zeroRate_bound {M : ℕ} (label : Option (Fin M)) (x : ℝ) :
    ‖zeroRate label x‖ ≤ ‖normalZeroFluxValue label x‖ := by
  have h := normal_ge_one label x
  rw [zeroRate,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (show 0 ≤ normalProfile label x by linarith only [h]),Real.norm_eq_abs]
  exact div_le_self (abs_nonneg _) h

private theorem zeroRate_local {M : ℕ} (label : Option (Fin M)) : LocallyIntegrable (zeroRate label) volume :=
  locally_integrable_of_norm_bound _ _ (zeroFlux_cont label) (zeroRate_measurable label) (zeroRate_bound label)

private theorem zeroRate_integral {M : ℕ} (label : Option (Fin M)) :
    (∫ x, zeroRate label x ∂cellMeasure) = 0 := by
  refine cellIntegral_odd _ ?_ (local_interval (zeroRate_local label) 0 b)
  filter_upwards [normalProfile_reflect_ae label] with x hx
  unfold zeroRate
  rw [zeroFlux_odd,hx,neg_div]

private theorem continuous_memLp (f : ℝ → ℝ) (hf : Continuous f) : MemLp f 2 cellMeasure := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn : ContinuousOn f (Icc a b))
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun x hx => hC x (Ioc_subset_Icc_self hx)))

/-- The periodic normalized zero-mode solution. The derivative is the
same integrated flux divided by the actual conductivity. -/
public noncomputable def normalZeroField {M : ℕ} (label : Option (Fin M)) : PeriodicLineField ℝ where
  value x := ∫ t in a..x, zeroRate label t
  derivative := zeroRate label
  valueL2 := continuous_memLp _ (intervalIntegral.continuous_primitive (local_interval (zeroRate_local label)) a)
  derivativeL2 := (continuous_memLp _ (zeroFlux_cont label)).of_le
    (zeroRate_measurable label).aestronglyMeasurable (ae_of_all _ (zeroRate_bound label))
  primitive := by intro x hx; rw [intervalIntegral.integral_same,zero_add]
  seam := by
    rw [intervalIntegral.integral_same,intervalIntegral.integral_of_le ends,← cellMeasure,zeroRate_integral]

/-- The zero-mode flux differentiates to the negative physical forcing. -/
public noncomputable def normalZeroFlux {M : ℕ} (label : Option (Fin M)) : PeriodicLineField ℝ where
  value := normalZeroFluxValue label
  derivative := fun x => -normalZeroSource label x
  valueL2 := continuous_memLp _ (zeroFlux_cont label)
  derivativeL2 := MemLp.of_bound (zeroSource_measurable label).neg.aestronglyMeasurable 1
    (ae_of_all _ fun x => by simpa only [norm_neg] using zeroSource_bound label x)
  primitive := by
    intro x hx
    unfold normalZeroFluxValue
    rw [intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add_adjacent_intervals (local_interval (zeroSource_local label) 0 a)
        (local_interval (zeroSource_local label) a x)]
    ring
  seam := by rw [zeroFlux_odd,normalZeroFluxValue,zeroSource_half,neg_zero,neg_zero]

/-- The actual zero mode attains the normal weak equation for the
projected physical gauge source on every periodic line test. -/
public theorem normalZero_weak {M : ℕ} (label : Option (Fin M)) (v : PeriodicLineField ℝ) :
    (∫ x, normalProfile label x*(normalZeroField label).derivative x*v.derivative x ∂cellMeasure) =
      ∫ x, normalZeroSource label x*v.value x ∂cellMeasure := by
  have h := (normalZeroFlux label).periodic_integrationByParts v
  have he (x : ℝ) : (normalZeroFlux label).value x*v.derivative x =
      normalProfile label x*(normalZeroField label).derivative x*v.derivative x := by
    change normalZeroFluxValue label x*v.derivative x =
      normalProfile label x*(normalZeroFluxValue label x/normalProfile label x)*v.derivative x
    rw [mul_div_cancel₀ _ (by linarith only [normal_ge_one label x])]
  simp_rw [he,normalZeroFlux,neg_mul] at h
  rwa [integral_neg,neg_neg] at h

/-- The normalized zero mode has the exact energy used in the public
Layer polynomial, including the two reflected half periods. -/
public theorem normalZero_energy {M : ℕ} (label : Option (Fin M)) :
    (∫ x, normalProfile label x*(normalZeroField label).derivative x^2 ∂cellMeasure) =
      zeroModeEnergy label := by
  let Q := normalProfile label
  let G := normalZeroFluxValue label
  let f := fun x => G x^2/Q x
  have hF (x : ℝ) : Q x*(normalZeroField label).derivative x^2 = f x := by
    change Q x*(G x/Q x)^2 = G x^2/Q x
    have hn : Q x ≠ 0 := by have h := normal_ge_one label x; linarith
    field_simp
  have hR : MemLp G 2 cellMeasure := continuous_memLp _ (zeroFlux_cont label)
  have hInt : Integrable f cellMeasure := by
    apply (hR.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mono'
    · exact ((zeroFlux_cont label).measurable.pow_const _).div (normal_measurable label)
        |>.aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      have h := normal_ge_one label x
      change ‖G x^2/Q x‖ ≤ ‖G x‖^2
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by linarith only [h])),Real.norm_eq_abs,sq_abs]
      exact div_le_self (sq_nonneg _) h
  have hi : IntervalIntegrable f volume 0 b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
    have hOn : IntegrableOn f (Ioc a b) volume := hInt
    exact hOn.mono_set (fun x hx => ⟨by linarith only [hx.1],hx.2⟩)
  have he : ∀ᵐ x ∂(volume : Measure ℝ), f (-x) = f x := by
    filter_upwards [normalProfile_reflect_ae label] with x h
    unfold f G Q
    rw [h,zeroFlux_odd,neg_sq]
  rw [show (fun x => Q x*(normalZeroField label).derivative x^2) = f from funext hF,
    cellIntegral_even f he hi]
  unfold f G normalZeroFluxValue normalZeroSource zeroModeEnergy Q
  simp_rw [intervalIntegral.integral_const_mul,neg_sq,mul_pow,mul_div_assoc]
  rw [intervalIntegral.integral_const_mul,div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8193/8192)]
  ring

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

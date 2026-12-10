module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochModalVariational
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Periodic flux and weak tests
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

private theorem cellEnds : (-(1 / 2 : ℝ)) ≤ 1 / 2 := by norm_num

section LineCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivatives of periodic line fields are Lebesgue-integrable on the period. -/
public theorem PeriodicLineField.intervalIntegrable_derivative (u : PeriodicLineField E) :
    IntervalIntegrable u.derivative volume (-(1/2 : ℝ)) (1/2) := by
  have : IsFiniteMeasure cellMeasure := by
    constructor
    unfold cellMeasure
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le cellEnds).2 (u.derivativeL2.integrable (by norm_num))

/-- The value specified by the primitive equation is absolutely continuous on the period. -/
public theorem PeriodicLineField.absolutelyContinuous (u : PeriodicLineField ℝ) :
    AbsolutelyContinuousOnInterval u.value (-(1/2 : ℝ)) (1/2) := by
  have hu := u.intervalIntegrable_derivative.absolutelyContinuousOnInterval_intervalIntegral
    (c := -(1/2 : ℝ)) left_mem_uIcc
  have h : AbsolutelyContinuousOnInterval (fun y => u.value (-(1/2)) +
      ∫ t in (-(1/2 : ℝ))..y, u.derivative t) (-(1/2 : ℝ)) (1/2) :=
    (contDiff_const.contDiffOn.absolutelyContinuousOnInterval (f := fun _ => u.value (-(1/2)))).fun_add hu
  apply h.congr
  intro y hy
  rw [uIcc_of_le cellEnds] at hy
  exact (u.primitive y hy).symm

variable [CompleteSpace E]

/-- The supplied derivative is the almost-everywhere derivative of the periodic representative. -/
public theorem PeriodicLineField.ae_hasDerivAt (u : PeriodicLineField E) :
    ∀ᵐ x ∂cellMeasure, HasDerivAt u.value (u.derivative x) x := by
  have hu := u.intervalIntegrable_derivative.ae_hasDerivAt_integral
  have hleft : ∀ᵐ x : ℝ ∂volume, x ≠ -(1/2 : ℝ) := by simp [ae_iff]
  have hright : ∀ᵐ x : ℝ ∂volume, x ≠ (1/2 : ℝ) := by simp [ae_iff]
  unfold cellMeasure
  apply (ae_restrict_iff' measurableSet_Ioc).2
  filter_upwards [hu, hleft, hright] with x hx _ hR hm
  have hi : x ∈ Ioo (-(1/2 : ℝ)) (1/2) := ⟨hm.1, lt_of_le_of_ne hm.2 hR⟩
  have ha := hx (by rw [uIcc_of_le cellEnds]; exact Ioo_subset_Icc_self hi) (-(1/2)) left_mem_uIcc
  apply (ha.const_add _).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hi.1 hi.2] with y hy
  exact u.primitive y (Ioo_subset_Icc_self hy)

end LineCalculus

/-- Integration by parts on the periodic line has no seam term. The two
derivatives are the fields already bound by the two primitive equations. -/
public theorem PeriodicLineField.periodic_integrationByParts (u v : PeriodicLineField ℝ) :
    (∫ x, u.value x * v.derivative x ∂cellMeasure) =
    -(∫ x, u.derivative x * v.value x ∂cellMeasure) := by
  have h := u.absolutelyContinuous.integral_mul_deriv_eq_deriv_mul v.absolutelyContinuous
  rw [intervalIntegral.integral_of_le cellEnds, intervalIntegral.integral_of_le cellEnds,
    ← cellMeasure, u.seam, v.seam, sub_self, zero_sub] at h
  have hu := u.ae_hasDerivAt
  have hv := v.ae_hasDerivAt
  rw [← integral_congr_ae (f := fun x => u.value x * deriv v.value x) (g := fun x => u.value x * v.derivative x)
      (by filter_upwards [hv] with x hx using congrArg (u.value x * ·) hx.deriv),
    ← integral_congr_ae (f := fun x => deriv u.value x * v.value x) (g := fun x => u.derivative x * v.value x)
      (by filter_upwards [hu] with x hx using congrArg (· * v.value x) hx.deriv)]
  exact h

/-- A continuous flux with the physical constitutive law and force balance
supplies the actual normal weak equation on every periodic line test. -/
public theorem normalModeEquation_of_flux {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (u flux : PeriodicLineField ℝ)
    (hflux : ∀ᵐ x ∂cellMeasure, flux.value x = normalProfile label x * u.derivative x)
    (hforce : ∀ᵐ x ∂cellMeasure, flux.derivative x =
      (modeKappa j)^2 * normalProfile label x * u.value x -
        modeSource (modeAlpha j) (modeBeta j) (normalProfile label) x) :
    NormalModeEquation label j u := by
  intro v
  have hparts := flux.periodic_integrationByParts v
  have hfirst : Integrable (fun x => flux.value x * v.derivative x) cellMeasure :=
    flux.valueL2.integrable_mul v.derivativeL2
  have hsecond : Integrable (fun x => ((modeKappa j)^2 * normalProfile label x * u.value x) * v.value x)
      cellMeasure := by
    have h := u.valueL2.integrable_mul v.valueL2
    have he : Integrable (fun x => normalProfile label x * (u.value x * v.value x)) cellMeasure :=
      h.bdd_mul (c := 2) (normalProfile_integrable label).aestronglyMeasurable <|
        ae_of_all _ fun x => by
          rcases normalProfile_binary label x with he | he <;> norm_num [he]
    simpa only [mul_assoc] using he.const_mul ((modeKappa j)^2)
  have hFluxInt : Integrable (fun x => flux.derivative x * v.value x) cellMeasure :=
    flux.derivativeL2.integrable_mul v.valueL2
  have hr : (fun x => modeSource (modeAlpha j) (modeBeta j) (normalProfile label) x * v.value x)
      =ᵐ[cellMeasure] (fun x => ((modeKappa j)^2 * normalProfile label x * u.value x) * v.value x -
        flux.derivative x * v.value x) := by
    filter_upwards [hforce] with x hx
    rw [hx]
    ring
  have hform : (fun x => normalProfile label x * modeCross (modeKappa j)
      u.value v.value u.derivative v.derivative x) =ᵐ[cellMeasure]
      (fun x => flux.value x * v.derivative x +
        ((modeKappa j)^2 * normalProfile label x * u.value x) * v.value x) := by
    filter_upwards [hflux] with x hx
    rw [hx]
    unfold modeCross
    ring
  unfold modeEnergy
  rw [integral_congr_ae hr, integral_congr_ae hform, integral_sub hsecond hFluxInt, integral_add hfirst hsecond,
    hparts]
  ring


/-- Integrability on any oriented subinterval of the fixed period. -/
public theorem PeriodicLineField.intervalIntegrable_subinterval (v : PeriodicLineField ℝ)
    {a b : ℝ} (ha : a ∈ Icc (-(1/2 : ℝ)) (1/2)) (hb : b ∈ Icc (-(1/2 : ℝ)) (1/2)) :
    IntervalIntegrable v.derivative volume a b := by
  apply v.intervalIntegrable_derivative.mono_set
  rw [uIcc_of_le cellEnds]
  exact uIcc_subset_Icc ha hb

/-- The integrated derivative is the difference of the values at any two
points of the period. -/
public theorem PeriodicLineField.integral_signed_derivative (v : PeriodicLineField ℝ)
    {a b : ℝ} (ha : a ∈ Icc (-(1/2 : ℝ)) (1/2)) (hb : b ∈ Icc (-(1/2 : ℝ)) (1/2)) :
    (∫ x in a..b, v.derivative x) = v.value b - v.value a := by
  have h₀ : -(1/2 : ℝ) ∈ Icc (-(1/2 : ℝ)) (1/2) := ⟨le_rfl,cellEnds⟩
  rw [← intervalIntegral.integral_interval_sub_left (v.intervalIntegrable_subinterval h₀ hb)
    (v.intervalIntegrable_subinterval h₀ ha)]
  have h₁ := v.primitive a ha
  have h₂ := v.primitive b hb
  linarith only [h₁,h₂]

/-- Reversing the sign of a periodic scalar field preserves admissibility. -/
@[expose] public noncomputable def PeriodicLineField.neg (v : PeriodicLineField ℝ) :
    PeriodicLineField ℝ where
  value := fun x => -v.value x
  derivative := fun x => -v.derivative x
  valueL2 := v.valueL2.neg
  derivativeL2 := v.derivativeL2.neg
  primitive := by
    intro x hx
    rw [intervalIntegral.integral_neg, ← neg_add, v.primitive x hx]
  seam := congrArg Neg.neg v.seam

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamilyBasic
public import Qatlib.Concepts.MbqcFlow.FlowDecision.DiagonalTraceDistance
public import Mathlib.Tactic.LinearCombination
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MbqcFlow.FlowDecision

/-! # Sharp deterministic approximation lower bound for all diagonal qubit targets

Three actual pure inputs, CPTP output positivity, complex linearity and the
half trace-distance population bound give the sharp lower bound for every
κ ≥ 1. No restriction is placed on competing channels or output purity.
Fixed source: an earlier research draft, commit 3f702397.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily
open Matrix
open scoped ComplexOrder

private def lowerPlus (a : ℝ) : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  ![(Real.sqrt a : ℂ), (Real.sqrt (1 - a) : ℂ)]
private def lowerMinus (a : ℝ) : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  ![(Real.sqrt a : ℂ), -(Real.sqrt (1 - a) : ℂ)]

private theorem lower_norm (a : ℝ) (ha : 0 ≤ a) : ‖(Real.sqrt a : ℂ)‖ ^ 2 = a := by
  simp [Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt ha]

private theorem lowerPlus_normalized (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Qatlib.Foundations.PureStateMath.Normalized (lowerPlus a) := by
  change ∑ i : Fin 2, ‖lowerPlus a i‖ ^ 2 = 1
  rw [Fin.sum_univ_two]
  change ‖(Real.sqrt a : ℂ)‖ ^ 2 + ‖(Real.sqrt (1-a) : ℂ)‖ ^ 2 = 1
  rw [lower_norm a ha0, lower_norm (1-a) (by linarith)]
  ring

private theorem lowerMinus_normalized (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Qatlib.Foundations.PureStateMath.Normalized (lowerMinus a) := by
  change ∑ i : Fin 2, ‖lowerMinus a i‖ ^ 2 = 1
  rw [Fin.sum_univ_two]
  change ‖(Real.sqrt a : ℂ)‖ ^ 2 + ‖-(Real.sqrt (1-a) : ℂ)‖ ^ 2 = 1
  rw [norm_neg, lower_norm a ha0, lower_norm (1-a) (by linarith)]
  ring

private theorem lower_input_sum (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    outerProduct (lowerPlus a) + outerProduct (lowerMinus a) =
      ((2 * a : ℝ) : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) +
      ((2 * (1-a) : ℝ) : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2)) := by
  have hs0 : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ha0
  have hs1 : (Real.sqrt (1-a) : ℂ) * (Real.sqrt (1-a) : ℂ) = ((1-a : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith : 0 ≤ 1-a)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, outerProduct_apply, lowerPlus, lowerMinus,
      Qatlib.Foundations.PureStateMath.Ket, hs0, hs1, ← two_mul, smul_eq_mul]

private theorem target_population_ket_zero (κ : ℝ) :
    (targetDensity κ (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) 0 0).re = 1 := by
  rw [target_population_zero, targetMass_eq]
  norm_num [Qatlib.Foundations.PureStateMath.Ket]

private theorem target_population_plus (κ a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (targetDensity κ (lowerPlus a) 0 0).re = (a + κ ^ 2 * (1-a))⁻¹ * a := by
  rw [target_population_zero, targetMass_eq]
  change (‖(Real.sqrt a : ℂ)‖ ^ 2 + κ^2 * ‖(Real.sqrt (1-a) : ℂ)‖ ^ 2)⁻¹ *
    ‖(Real.sqrt a : ℂ)‖ ^ 2 = _
  rw [lower_norm a ha0, lower_norm (1-a) (by linarith)]

private theorem target_population_minus (κ a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (targetDensity κ (lowerMinus a) 0 0).re = (a + κ ^ 2 * (1-a))⁻¹ * a := by
  rw [target_population_zero, targetMass_eq]
  change (‖(Real.sqrt a : ℂ)‖ ^ 2 + κ^2 * ‖-(Real.sqrt (1-a) : ℂ)‖ ^ 2)⁻¹ *
    ‖(Real.sqrt a : ℂ)‖ ^ 2 = _
  rw [norm_neg, lower_norm a ha0, lower_norm (1-a) (by linarith)]

private theorem population_weight (κ : ℝ) (hκ : 1 ≤ κ) :
    (κ / (κ + Real.sqrt 2) + κ ^ 2 * (1 - κ / (κ + Real.sqrt 2)))⁻¹ *
      (κ / (κ + Real.sqrt 2)) = 1 / (Real.sqrt 2 * κ + 1) := by
  have hk0 : 0 < κ := by linarith
  have hd1 : 0 < κ + Real.sqrt 2 := by positivity
  have hd2 : 0 < Real.sqrt 2 * κ + 1 := by positivity
  have he : κ / (κ + Real.sqrt 2) + κ ^ 2 * (1 - κ / (κ + Real.sqrt 2)) =
      (κ / (κ + Real.sqrt 2)) * (Real.sqrt 2 * κ + 1) := by
    field_simp
    ring
  rw [he]
  field_simp

private theorem lower_scalar (κ δ : ℝ) (hκ : 1 ≤ κ)
    (h : κ / (κ + Real.sqrt 2) * (1 - δ) ≤ 1 / (Real.sqrt 2 * κ + 1) + δ) :
    sharpError κ ≤ δ := by
  have hk0 : 0 < κ := by linarith
  have hd1 : 0 < κ + Real.sqrt 2 := by positivity
  have hd2 : 0 < Real.sqrt 2 * κ + 1 := by positivity
  have hid : sharpError κ * (κ / (κ + Real.sqrt 2) + 1) =
      κ / (κ + Real.sqrt 2) - 1 / (Real.sqrt 2 * κ + 1) := by
    unfold sharpError
    field_simp
    ring_nf
    norm_num
  have hp : 0 < κ / (κ + Real.sqrt 2) + 1 := by positivity
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith

theorem deterministic_family_error_lower_bound : FamilyLowerBoundSpecification := by
  intro κ hκ Φ δ hbound
  have hk0 : 0 < κ := by linarith
  have hd1 : 0 < κ + Real.sqrt 2 := by positivity
  let a : ℝ := κ / (κ + Real.sqrt 2)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    apply (div_le_one hd1).mpr
    linarith [Real.sqrt_nonneg (2 : ℝ)]
  have hpN := lowerPlus_normalized a ha0 ha1
  have hmN := lowerMinus_normalized a ha0 ha1
  have h0 := (pure_population_error_le κ hκ Φ (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))
    (normalized_ket _)).trans (hbound _ (normalized_ket _))
  have hp := (pure_population_error_le κ hκ Φ (lowerPlus a) hpN).trans (hbound _ hpN)
  have hm := (pure_population_error_le κ hκ Φ (lowerMinus a) hmN).trans (hbound _ hmN)
  rw [target_population_ket_zero] at h0
  rw [target_population_plus κ a ha0 ha1] at hp
  rw [target_population_minus κ a ha0 ha1] at hm
  have hw : (a + κ ^ 2 * (1-a))⁻¹ * a = 1 / (Real.sqrt 2 * κ + 1) :=
    population_weight κ hκ
  rw [hw] at hp hm
  have h1 : 0 ≤ (Φ.map (outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2))) 0 0).re := by
    have hρ := Φ.preservesDensity (isDensityOperator_outerProduct (normalized_ket (1 : Fin 2)))
    exact (RCLike.nonneg_iff.mp (hρ.1.diag_nonneg (i := (0 : Fin 2)))).1
  have hsum := congrArg (fun A : Operator 2 => (Φ.map A 0 0).re)
    (lower_input_sum a ha0 ha1)
  simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hsum
  have h0lower : 1 - δ ≤ (Φ.map (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))) 0 0).re := by
    have := (abs_le.mp h0).1
    linarith
  have hpupper := (abs_le.mp hp).2
  have hmupper := (abs_le.mp hm).2
  have hw0 := mul_le_mul_of_nonneg_left h0lower ha0
  have hw1 := mul_nonneg (sub_nonneg.mpr ha1) h1
  apply lower_scalar κ δ hκ
  change a * (1-δ) ≤ 1 / (Real.sqrt 2 * κ + 1) + δ
  nlinarith

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily

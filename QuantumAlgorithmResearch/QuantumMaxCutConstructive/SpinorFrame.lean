import Qatlib.Concepts.ChannelTheory.Stinespring.ShadowEstimator
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# Cartesian Bloch vector to a concrete two-chart spinor frame

The only mathematical premise of `spinorFrame_correct` is the squared Euclidean
normalization of the three real input coordinates. The ket, both columns of its
frame, unitarity, and its pure Bloch projector are constructed explicitly.

The north chart is used when `a 2 >= 0`, and the south chart otherwise. Their
denominators are bounded away from zero in their respective branches.
This draft has not been checked by Lean; no current compilation is claimed.
-/

open Matrix
open scoped BigOperators Matrix

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive

noncomputable section

/-- A stable two-chart choice of a normalized spinor for a unit Bloch vector.
Normalization is a conclusion below, not part of this raw definition. -/
def cartesianSpinor (a : Fin 3 → ℝ) : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  if 0 ≤ a 2 then
    ![(Real.sqrt ((1 + a 2) / 2) : ℂ),
      ((a 0 : ℂ) + Complex.I * (a 1 : ℂ)) /
        (Real.sqrt (2 * (1 + a 2)) : ℂ)]
  else
    ![((a 0 : ℂ) - Complex.I * (a 1 : ℂ)) /
        (Real.sqrt (2 * (1 - a 2)) : ℂ),
      (Real.sqrt ((1 - a 2) / 2) : ℂ)]

/-- The second column is the canonical conjugate-orthogonal vector. -/
def frameFromSpinor (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ψ 0, -star (ψ 1); ψ 1, star (ψ 0)]

/-- The actual local frame used by the pair-state construction. -/
def spinorFrame (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  frameFromSpinor (cartesianSpinor a)

private def coordinateBloch (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 : ℂ) + (z : ℂ)) / 2,
      ((x : ℂ) - Complex.I * (y : ℂ)) / 2;
      ((x : ℂ) + Complex.I * (y : ℂ)) / 2,
      ((1 : ℂ) - (z : ℂ)) / 2]

/-- Replace the half-angle root by half the common chart denominator. -/
private theorem sqrt_half_eq_half_sqrt_two_mul (t : ℝ) :
    Real.sqrt (t / 2) = Real.sqrt (2 * t) / 2 := by
  have hfour : Real.sqrt (4 : ℝ) = 2 := by
    have hsquare := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4)
    have hnonneg := Real.sqrt_nonneg (4 : ℝ)
    nlinarith only [hsquare, hnonneg]
  have h : Real.sqrt (2 * t) = 2 * Real.sqrt (t / 2) := by
    calc
      Real.sqrt (2 * t) = Real.sqrt (4 * (t / 2)) := by
        congr 1
        ring
      _ = Real.sqrt 4 * Real.sqrt (t / 2) :=
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (t / 2)
      _ = 2 * Real.sqrt (t / 2) := by rw [hfour]
  linarith

/-- Four concrete outer-product entries for the north root form. -/
private theorem north_root_outer (x y z r : ℝ)
    (hr : 0 < r) (hrsq : r ^ 2 = 2 * (1 + z))
    (hsphere : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    outerProduct (![(r : ℂ) / 2,
      ((x : ℂ) + Complex.I * (y : ℂ)) / (r : ℂ)] : Qatlib.Foundations.PureStateMath.QState (Fin 2)) =
      coordinateBloch x y z := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz : 0 < 1 + z := by nlinarith [mul_pos hr hr]
  have hzC : (1 : ℂ) + (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hrsqC : (r : ℂ) ^ 2 = 2 * (1 + (z : ℂ)) := by exact_mod_cast hrsq
  have hxy : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 =
      (1 - (z : ℂ)) * (1 + (z : ℂ)) := by
    have hreal : x ^ 2 + y ^ 2 = (1 - z) * (1 + z) := by nlinarith [hsphere]
    exact_mod_cast hreal
  have hprod : ((x : ℂ) + Complex.I * (y : ℂ)) *
      ((x : ℂ) - Complex.I * (y : ℂ)) =
        (1 - (z : ℂ)) * (1 + (z : ℂ)) := by
    calc
      _ = (x : ℂ) ^ 2 - Complex.I ^ 2 * (y : ℂ) ^ 2 := by ring
      _ = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = _ := hxy
  have hconjR : (starRingEnd ℂ) ((r : ℂ) / 2) = (r : ℂ) / 2 := by
    simp [Complex.conj_ofNat]
  have hconjXY : (starRingEnd ℂ)
      (((x : ℂ) + Complex.I * (y : ℂ)) / (r : ℂ)) =
        ((x : ℂ) - Complex.I * (y : ℂ)) / (r : ℂ) := by
    simp [sub_eq_add_neg]
  ext i j
  fin_cases i <;> fin_cases j
  · change ((r : ℂ) / 2) * (starRingEnd ℂ) ((r : ℂ) / 2) =
      (1 + (z : ℂ)) / 2
    rw [hconjR]
    calc
      _ = (r : ℂ) ^ 2 / 4 := by ring
      _ = (1 + (z : ℂ)) / 2 := by rw [hrsqC]; ring
  · change ((r : ℂ) / 2) * (starRingEnd ℂ)
      (((x : ℂ) + Complex.I * (y : ℂ)) / (r : ℂ)) =
        ((x : ℂ) - Complex.I * (y : ℂ)) / 2
    rw [hconjXY]
    field_simp [hrC]
  · change (((x : ℂ) + Complex.I * (y : ℂ)) / (r : ℂ)) *
      (starRingEnd ℂ) ((r : ℂ) / 2) =
        ((x : ℂ) + Complex.I * (y : ℂ)) / 2
    rw [hconjR]
    field_simp [hrC]
  · change (((x : ℂ) + Complex.I * (y : ℂ)) / (r : ℂ)) *
      (starRingEnd ℂ) (((x : ℂ) + Complex.I * (y : ℂ)) / (r : ℂ)) =
        (1 - (z : ℂ)) / 2
    rw [hconjXY, div_mul_div_comm, ← pow_two, hprod, hrsqC]
    field_simp [hzC]

/-- The two explicit charts produce the required Cartesian pure-state matrix. -/
theorem cartesianSpinor_outer (a : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) :
    outerProduct (cartesianSpinor a) = coordinateBloch (a 0) (a 1) (a 2) := by
  have hsphere : (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 = 1 := by
    simpa only [Fin.sum_univ_three] using ha
  by_cases hz : 0 ≤ a 2
  · have hpos : 0 < 2 * (1 + a 2) := by positivity
    have hr : 0 < Real.sqrt (2 * (1 + a 2)) := Real.sqrt_pos.mpr hpos
    have hrsq : Real.sqrt (2 * (1 + a 2)) ^ 2 = 2 * (1 + a 2) :=
      Real.sq_sqrt hpos.le
    simp only [cartesianSpinor, ite_eq_left hz, sqrt_half_eq_half_sqrt_two_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    exact north_root_outer (a 0) (a 1) (a 2)
      (Real.sqrt (2 * (1 + a 2))) hr hrsq hsphere
  · have hzneg : a 2 < 0 := lt_of_not_ge hz
    have hpos : 0 < 2 * (1 - a 2) := by linarith
    have hr : 0 < Real.sqrt (2 * (1 - a 2)) := Real.sqrt_pos.mpr hpos
    have hrsq : Real.sqrt (2 * (1 - a 2)) ^ 2 = 2 * (1 + -(a 2)) := by
      simpa only [sub_eq_add_neg] using Real.sq_sqrt hpos.le
    have hsphere' : (a 0) ^ 2 + (-(a 1)) ^ 2 + (-(a 2)) ^ 2 = 1 := by
      nlinarith [hsphere]
    have hn := north_root_outer (a 0) (-(a 1)) (-(a 2))
      (Real.sqrt (2 * (1 - a 2))) hr hrsq hsphere'
    simp only [cartesianSpinor, ite_eq_right hz, sqrt_half_eq_half_sqrt_two_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    ext i j
    fin_cases i <;> fin_cases j
    · have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hn
      simpa [coordinateBloch, outerProduct_apply, sub_eq_add_neg] using he
    · have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hn
      simpa [coordinateBloch, outerProduct_apply, sub_eq_add_neg] using he
    · have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hn
      simpa [coordinateBloch, outerProduct_apply, sub_eq_add_neg] using he
    · have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hn
      simpa [coordinateBloch, outerProduct_apply, sub_eq_add_neg] using he

private theorem coordinateBloch_eq_pauli (a : Fin 3 → ℝ) :
    coordinateBloch (a 0) (a 1) (a 2) =
      (1 / 2 : ℂ) • (1 + ∑ k : Fin 3, (a k : ℂ) • pauliMatrix k) := by
  rw [Fin.sum_univ_three, pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coordinateBloch, pauliX, pauliY, pauliZ] <;> ring

/-- For a two-component ket, trace one makes the explicit conjugate frame
unitary. The caller below obtains trace one from the actual Cartesian matrix. -/
private theorem frameFromSpinor_unitary_of_trace
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (htrace : Matrix.trace (outerProduct ψ) = 1) :
    frameFromSpinor ψ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hsum : ψ 0 * (starRingEnd ℂ) (ψ 0) + ψ 1 * (starRingEnd ℂ) (ψ 1) = 1 := by
    simpa only [Matrix.trace_fin_two, outerProduct_apply] using htrace
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [frameFromSpinor, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    first | simpa only [mul_comm, add_comm] using hsum | ring

theorem spinorFrame_column_zero (a : Fin 3 → ℝ) :
    (fun i : Fin 2 => spinorFrame a i 0) = cartesianSpinor a := by
  funext i
  fin_cases i <;> rfl

/-- A unit Cartesian Bloch vector gives an actual unitary eigenframe and its
pure Bloch projector. No normalization, positivity, or frame identity is
assumed in this theorem. -/
theorem spinorFrame_correct (a : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) :
    spinorFrame a ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      outerProduct (fun i : Fin 2 => spinorFrame a i 0) =
        (1 / 2 : ℂ) • (1 + ∑ k : Fin 3, (a k : ℂ) • pauliMatrix k) := by
  have houter := cartesianSpinor_outer a ha
  have htrace : Matrix.trace (outerProduct (cartesianSpinor a)) = 1 := by
    rw [houter]
    norm_num [coordinateBloch, Matrix.trace_fin_two]
    ring
  refine ⟨frameFromSpinor_unitary_of_trace (cartesianSpinor a) htrace, ?_⟩
  rw [spinorFrame_column_zero]
  exact houter.trans (coordinateBloch_eq_pauli a)

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive

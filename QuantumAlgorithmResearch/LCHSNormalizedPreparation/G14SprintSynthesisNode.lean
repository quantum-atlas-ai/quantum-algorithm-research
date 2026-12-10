module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSynthesisAccuracy
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSynthesisBisection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Certified rotation error against an original rational probability -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

private noncomputable def cayleyHalfC (x : ℝ) : ℝ := (1 - x ^ 2) / (1 + x ^ 2)
private noncomputable def cayleyHalfS (x : ℝ) : ℝ := 2 * x / (1 + x ^ 2)
private noncomputable def cayleyDoubleS (x : ℝ) : ℝ := 4 * x * (1 - x ^ 2) / (1 + x ^ 2) ^ 2

/-- Half-angle Cayley coordinates are on the real unit circle. -/
private theorem halfCoords_circle (x : ℝ) :
    cayleyHalfC x ^ 2 + cayleyHalfS x ^ 2 = 1 := by
  unfold cayleyHalfC cayleyHalfS
  field_simp
  ring

/-- The doubled Cayley coordinates are on the real unit circle. -/
private theorem doubleCoords_circle (x : ℝ) :
    realDoubledCayleyCos x ^ 2 + cayleyDoubleS x ^ 2 = 1 := by
  unfold realDoubledCayleyCos cayleyDoubleS
  field_simp
  ring

/-- The operated active branch has the double-angle coordinates used by the search. -/
private theorem active_half (x : ℝ) :
    activeRotation (rotation (cayleyHalfC x) (cayleyHalfS x)) =
      rotation (realDoubledCayleyCos x) (cayleyDoubleS x) := by
  rw [active_rotation_square]
  congr 1
  · unfold cayleyHalfC cayleyHalfS realDoubledCayleyCos
    field_simp
    ring
  · unfold cayleyHalfC cayleyHalfS cayleyDoubleS
    field_simp
    ring

/-- Subtraction of two real rotations subtracts their two coordinates. -/
private theorem rotation_sub (a b c d : ℝ) :
    rotation a b - rotation c d = rotation (a - c) (b - d) := by
  ext i j
  cases i <;> cases j <;> simp [rotation, Matrix.sub_apply, sub_eq_add_neg, add_comm]

/-- The induced Euclidean norm squared of the real rotation form is its coordinate norm squared,
even when the coordinates are not normalized. -/
private theorem rotation_norm_sq (a b : ℝ) : ‖rotation a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hh : (rotation a b)ᴴ * rotation a b = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) • 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [rotation, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.conj_ofReal,
        Matrix.smul_apply] <;> ring
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hh, norm_smul, norm_one,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The squared half-angle chord is exactly the squared parameter distance times the
positive Cayley denominator factor. -/
private theorem half_chord_sq (u v : ℝ) :
    (cayleyHalfC u - cayleyHalfC v) ^ 2 + (cayleyHalfS u - cayleyHalfS v) ^ 2 =
      4 * (u - v) ^ 2 / ((1 + u ^ 2) * (1 + v ^ 2)) := by
  unfold cayleyHalfC cayleyHalfS
  field_simp
  ring

/-- The half-angle rotation is Lipschitz in the Cayley parameter. -/
private theorem half_chord_le (u v : ℝ) (huv : u ≤ v) :
    ‖rotation (cayleyHalfC u) (cayleyHalfS u) -
      rotation (cayleyHalfC v) (cayleyHalfS v)‖ ≤ 2 * (v - u) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
  rw [rotation_sub, rotation_norm_sq, half_chord_sq]
  have hden : 1 ≤ (1 + u ^ 2) * (1 + v ^ 2) :=
    one_le_mul_of_one_le_of_one_le (by linarith [sq_nonneg u]) (by linarith [sq_nonneg v])
  calc
    4 * (u - v) ^ 2 / ((1 + u ^ 2) * (1 + v ^ 2)) ≤ 4 * (u - v) ^ 2 :=
      div_le_self (by positivity) hden
    _ = (2 * (v - u)) ^ 2 := by ring

/-- The actual active commutator doubles the Lipschitz bound on its half-angle core. -/
private theorem double_chord_le (u v : ℝ) (huv : u ≤ v) :
    ‖rotation (realDoubledCayleyCos u) (cayleyDoubleS u) -
      rotation (realDoubledCayleyCos v) (cayleyDoubleS v)‖ ≤ 4 * (v - u) := by
  rw [← active_half u, ← active_half v]
  have h := active_rotation_error _ _
    (circle_rotation_unitary _ _ (halfCoords_circle v))
    (circle_rotation_unitary _ _ (halfCoords_circle u))
  linarith [half_chord_le u v huv]

/-- A root in the initial interval has the nonnegative sine of the intended
single-qubit rotation. -/
private theorem double_sine_at_root (q : ℚ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (x : ℝ)
    (hx : x ∈ Set.Icc 0 (1 / 2)) (hc : realDoubledCayleyCos x = Real.sqrt (1 - (q : ℝ))) :
    cayleyDoubleS x = Real.sqrt (q : ℝ) := by
  have hxin : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    (sq_le_sq₀ hx.1 (by norm_num)).mpr hx.2
  have hsin : 0 ≤ cayleyDoubleS x := by
    unfold cayleyDoubleS
    exact div_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith)) (by positivity)
  have hs := doubleCoords_circle x
  rw [hc, Real.sq_sqrt (by exact_mod_cast sub_nonneg.mpr hq₁)] at hs
  apply (sq_eq_sq₀ hsin (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by exact_mod_cast hq₀)]
  linarith

/-- The executable lower endpoint of bisection gives a rotation whose error against the
original probability is at most twice the dyadic tolerance. -/
theorem bisection_rotation_error (q : ℚ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (bits : ℕ) :
    let x := (bisectHalfTangent q bits).1
    ‖rotation ((doubledCayleyCos x : ℝ) / (doubledCayleyDen x : ℝ))
        ((doubledCayleySin x : ℝ) / (doubledCayleyDen x : ℝ)) -
      rotation (Real.sqrt (1 - (q : ℝ))) (Real.sqrt (q : ℝ))‖ ≤ 2 * (1 / (2 : ℝ) ^ bits) := by
  obtain ⟨root, hroot, hc, _, hl, hu, _, hw⟩ := bisectHalfTangent_bracket q hq₀ hq₁ bits
  let x := (bisectHalfTangent q bits).1
  let y := (bisectHalfTangent q bits).2
  have hs : cayleyDoubleS (x : ℝ) = (doubledCayleySin x : ℝ) / (doubledCayleyDen x : ℝ) := by
    simp [cayleyDoubleS, doubledCayleySin, doubledCayleyDen]
  change ‖rotation ((doubledCayleyCos x : ℝ) / (doubledCayleyDen x : ℝ))
      ((doubledCayleySin x : ℝ) / (doubledCayleyDen x : ℝ)) -
    rotation (Real.sqrt (1 - (q : ℝ))) (Real.sqrt (q : ℝ))‖ ≤ _
  rw [← realDoubledCayleyCos_rat, ← hs, ← hc, ← double_sine_at_root q hq₀ hq₁ root hroot hc]
  change (y : ℝ) - (x : ℝ) = (1 / 2 : ℝ) ^ (bits + 1) at hw
  have hwidth : 4 * (root - (x : ℝ)) ≤ 2 * (1 / (2 : ℝ) ^ bits) := by
    rw [pow_succ, div_pow, one_pow] at hw
    linarith only [hw, show root ≤ (y : ℝ) from hu]
  exact (double_chord_le (x : ℝ) root hl).trans hwidth

/-- The actual emitted two-wire word fixes the inactive branch and approximates the
intended probability rotation on the active branch within three dyadic mesh units. -/
theorem bounded_rotation_probability_error (q : ℚ) (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (bits depth : ℕ) (word : List FiniteGateCode)
    (h : boundedRotation q bits depth 0 1 = some word) :
    ∃ A : Matrix Bool Bool ℂ,
      relabelGate (finTwoArrowEquiv Bool) (finiteCodeWordMatrix 2 word) =
        select (fun b : Bool => if b then A else 1) ∧
      ‖A - rotation (Real.sqrt (1 - (q : ℝ))) (Real.sqrt (q : ℝ))‖ ≤
        3 * (1 / (2 : ℝ) ^ bits) := by
  obtain ⟨A, hA, ha⟩ := bounded_rotation_cayley_error q hq₀.ne' bits depth word h
  refine ⟨A, hA, ?_⟩
  have hb := bisection_rotation_error q hq₀.le hq₁ bits
  let x := (bisectHalfTangent q bits).1
  let R := rotation ((doubledCayleyCos x : ℝ) / (doubledCayleyDen x : ℝ))
    ((doubledCayleySin x : ℝ) / (doubledCayleyDen x : ℝ))
  let V := rotation (Real.sqrt (1 - (q : ℝ))) (Real.sqrt (q : ℝ))
  change ‖A - V‖ ≤ _
  rw [show A - V = (A - R) + (R - V) by abel]
  exact (norm_add_le _ _).trans (by linarith only [ha, hb])

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup

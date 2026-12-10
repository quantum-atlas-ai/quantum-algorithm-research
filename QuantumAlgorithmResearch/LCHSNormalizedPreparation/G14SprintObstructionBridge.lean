module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintObstruction
public import Qatlib.Concepts.UnbiasedBases.ThreeBasis.SolovayKitaevCount
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Public word evaluator is the positive-square-root instance
`ctEval w = ctEvalE √2 w`, so the dyadic length lower bound applies to the alphabet
`ctGen = {H, T, T†}` used by the G14 sprint compiler.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintObstruction

open Matrix
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo (tPhase tPhaseInv
  tPhase_eq tPhaseInv_eq tPhase_mul_inv tPhase_pow_eight)
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.CliffordT (hGateM tGateM)
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2 (ctGen ctEval ctEval_cons)

theorem sqrt_two_inv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  apply inv_eq_of_mul_eq_one_right
  rw [mul_div_assoc', hs]
  ring

theorem tPhase_c : tPhase = toC (Real.sqrt 2) (0, 1, 0, 1) / 2 := by
  rw [tPhase_eq, sqrt_two_inv]
  simp only [toC, toR]
  push_cast
  ring

theorem tPhaseInv_c : tPhaseInv = toC (Real.sqrt 2) (0, 1, 0, -1) / 2 := by
  rw [tPhaseInv_eq, sqrt_two_inv]
  simp only [toC, toR]
  push_cast
  ring

theorem tPhase_pow_seven : tPhase ^ 7 = tPhaseInv := by
  have h8 : tPhase ^ 7 * tPhase = 1 := by
    have h := tPhase_pow_eight
    rw [show (8 : ℕ) = 7 + 1 from rfl, pow_succ] at h
    exact h
  calc tPhase ^ 7 = tPhase ^ 7 * (tPhase * tPhaseInv) := by
        rw [tPhase_mul_inv, mul_one]
    _ = (tPhase ^ 7 * tPhase) * tPhaseInv := by ring
    _ = tPhaseInv := by rw [h8, one_mul]

theorem tGateM_pow (n : ℕ) : tGateM ^ n = Matrix.of fun a b =>
    if a = b then (if a = 0 then 1 else tPhase ^ n) else 0 := by
  induction n with
  | zero =>
      ext a b
      fin_cases a <;> fin_cases b <;> simp
  | succ n ih =>
      rw [pow_succ, ih]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, tGateM, Matrix.of_apply, pow_succ]

/-- The alphabet of this module is exactly the Public alphabet. -/
theorem genM_eq_ctGen (i : Fin 3) : genM (Real.sqrt 2) i = ctGen i := by
  fin_cases i
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [genM_apply, genNF, ctGen, hGateM, sqrt_two_inv, toC, toR] <;>
      ring
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [genM_apply, genNF, ctGen, tGateM, tPhase_c, toC, toR]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [genM_apply, genNF, ctGen, tGateM_pow, tPhase_pow_seven, tPhaseInv_c, toC, toR]

theorem ctEval_eq_ctEvalE (w : List (Fin 3)) : ctEval w = ctEvalE (Real.sqrt 2) w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [ctEval_cons, ih, ctEvalE_cons, genM_eq_ctGen]

/-- The first-column probability of a Public Clifford+T word of length `ℓ` stays at least
`1 / (6 * 16 ^ ℓ)` from the non-dyadic target `1 / 3`. -/
theorem ctEval_probability_lower_bound (w : List (Fin 3)) :
    1 / (6 * (((4 ^ w.length : ℕ) : ℝ)) ^ 2)
      ≤ |(Complex.normSq (ctEval w 0 0) : ℝ) - 1 / 3| := by
  rw [ctEval_eq_ctEvalE]
  exact probability_lower_bound (Real.sqrt 2) (Real.sq_sqrt (by norm_num)) w

/-- A Public word that meets the certified error `6 / 2 ^ b` against `1 / 3` has
`2 ^ b ≤ 36 * 2 ^ (4 * ℓ)`. -/
theorem ctEval_certified_length_lower_bound (w : List (Fin 3)) (b : ℕ)
    (hb : |(Complex.normSq (ctEval w 0 0) : ℝ) - 1 / 3| ≤ 6 / ((2 ^ b : ℕ) : ℝ)) :
    2 ^ b ≤ 36 * 2 ^ (4 * w.length) := by
  rw [ctEval_eq_ctEvalE] at hb
  exact certified_length_lower_bound (Real.sqrt 2) (Real.sq_sqrt (by norm_num)) w b hb

/-- In exponent form: a Public word that meets the certified error `6 / 2 ^ b` against `1 / 3`
has length at least `(b - 5) / 4`. -/
theorem ctEval_certified_length_lower_bound' (w : List (Fin 3)) (b : ℕ)
    (hb : |(Complex.normSq (ctEval w 0 0) : ℝ) - 1 / 3| ≤ 6 / ((2 ^ b : ℕ) : ℝ)) :
    b < 6 + 4 * w.length := by
  rw [ctEval_eq_ctEvalE] at hb
  exact certified_length_lower_bound' (Real.sqrt 2) (Real.sq_sqrt (by norm_num)) w b hb

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintObstruction

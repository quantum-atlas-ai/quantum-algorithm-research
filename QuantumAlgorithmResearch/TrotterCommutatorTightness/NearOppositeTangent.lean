import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingCoefficientSeries
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth
/-! First epsilon variations of the original normalized matrix coefficients.
The square-zero extension records value and derivative, with the original
noncommutative multiplication order. No time-log or derivative interchange
is assumed. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix TrotterConnectedIsingResearch
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev LocalMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev Tangent := TrivSqZeroExt LocalMatrix LocalMatrix

/-- A named constructor prevents tuple elaboration from selecting the
componentwise `Prod` multiplication instead of the square-zero ring. -/
def tangentPair {R : Type} (x y : R) : TrivSqZeroExt R R := (x,y)

@[simp] theorem tangentPair_fst {R : Type} (x y : R) : (tangentPair x y).fst=x := rfl
@[simp] theorem tangentPair_snd {R : Type} (x y : R) : (tangentPair x y).snd=y := rfl

def tangentEval (z : Tangent) (ε : ℝ) : LocalMatrix := z.fst + ε • z.snd

@[simp] theorem tangentEval_zero (z : Tangent) : tangentEval z 0 = z.fst := by
  simp [tangentEval]

@[simp] theorem tangent_fst_pow (z : Tangent) (n : ℕ) : (z^n).fst = z.fst^n :=
  map_pow (TrivSqZeroExt.fstHom ℝ LocalMatrix LocalMatrix) z n

@[simp] theorem tangent_snd_mul (z w : Tangent) :
    (z*w).snd = z.fst*w.snd + z.snd*w.fst := rfl

theorem tangentEval_hasDerivAt (z : Tangent) : HasDerivAt (tangentEval z) z.snd 0 := by
  change HasDerivAt (fun ε : ℝ => z.fst + ε • z.snd) z.snd 0
  have h : HasDerivAt (fun ε : ℝ => ε • z.snd) z.snd 0 := by
    simpa using! (hasDerivAt_id (0 : ℝ)).smul_const z.snd
  exact h.const_add z.fst

theorem tangent_pow_hasDerivAt (z : Tangent) (n : ℕ) :
    HasDerivAt (fun ε => tangentEval z ε ^ n) (z^n).snd 0 := by
  induction n with
  | zero => simpa using! hasDerivAt_const (0 : ℝ) (1 : LocalMatrix)
  | succ n ih =>
    simpa only [pow_succ, tangent_snd_mul, tangent_fst_pow, tangentEval_zero, add_comm] using! ih.fun_mul (tangentEval_hasDerivAt z)

theorem tangent_coefficient_fst (xs : List Tangent) (n : ℕ) :
    (PowerSeries.coeff n (coefficientWord xs)).fst =
      suzukiSeries (xs.map TrivSqZeroExt.fst) n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [coefficientWord]
  | cons X xs ih =>
    change (PowerSeries.coeff n (coefficientExp X 1 * coefficientWord xs)).fst = _
    rw [PowerSeries.coeff_mul, TrivSqZeroExt.fst_sum]
    simp only [List.map_cons, suzukiSeries]
    apply Finset.sum_congr rfl
    intro kl _
    simp only [TrivSqZeroExt.fst_mul, coefficientExp_coeff, TrivSqZeroExt.fst_smul,
      tangent_fst_pow, one_pow, one_div, ih]

/-- Actual finite matrix coefficients differentiated in epsilon. All Taylor
factorials are inherited from `suzukiSeries`, not introduced by a new model. -/
theorem tangent_coefficient_hasDerivAt (xs : List Tangent) (n : ℕ) :
    HasDerivAt (fun ε => suzukiSeries (xs.map (fun z => tangentEval z ε)) n)
      (PowerSeries.coeff n (coefficientWord xs)).snd 0 := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => simpa [coefficientWord] using! hasDerivAt_const (0 : ℝ) (1 : LocalMatrix)
    | succ n => simpa [coefficientWord] using! hasDerivAt_const (0 : ℝ) (0 : LocalMatrix)
  | cons X xs ih =>
    change HasDerivAt (fun ε => ∑ kl ∈ Finset.antidiagonal n,
      (((kl.1.factorial : ℝ)⁻¹) • tangentEval X ε ^ kl.1) *
        suzukiSeries (xs.map (fun z => tangentEval z ε)) kl.2) _ 0
    have hd := HasDerivAt.fun_sum (u := Finset.antidiagonal n) (fun kl _ =>
      ((tangent_pow_hasDerivAt X kl.1).const_smul ((kl.1.factorial : ℝ)⁻¹)).fun_mul
        (ih kl.2))
    convert hd using 1
    change (PowerSeries.coeff n (coefficientExp X 1 * coefficientWord xs)).snd = _
    rw [PowerSeries.coeff_mul, TrivSqZeroExt.snd_sum]
    apply Finset.sum_congr rfl
    intro kl _
    simp only [tangent_snd_mul, coefficientExp_coeff, one_pow, one_div,
      TrivSqZeroExt.snd_smul, tangent_fst_pow,
      tangentEval_zero, tangent_coefficient_fst, smul_mul_assoc]
    simp only [Pi.smul_apply, tangentEval_zero, smul_add, smul_mul_assoc]
    abel

/-- The tangent list is only a representation of the original generator
recursion. Its evaluation equality below fixes the actual consumer. -/
def tangentSuzuki (hs : List Tangent) : ℕ → List Tangent
  | 0 => hs.map (fun z => (1/2 : ℝ) • z) ++
      hs.reverse.map (fun z => (1/2 : ℝ) • z)
  | k+1 =>
    let xs := tangentSuzuki hs k
    let a := recursiveSuzukiScale k
    let outer := xs.map (fun z => a • z)
    let middle := xs.map (fun z => (1-4*a) • z)
    outer ++ outer ++ middle ++ outer ++ outer

theorem tangentEval_smul (z : Tangent) (a ε : ℝ) :
    tangentEval (a • z) ε = a • tangentEval z ε := by
  simp [tangentEval, smul_add, smul_smul, mul_comm]

theorem tangentSuzuki_eval (hs : List Tangent) (k : ℕ) (ε : ℝ) :
    (tangentSuzuki hs k).map (fun z => tangentEval z ε) =
      recursiveSuzukiGenerators (hs.map (fun z => tangentEval z ε)) k := by
  induction k with
  | zero =>
    simp [tangentSuzuki, recursiveSuzukiGenerators, List.map_map,
      Function.comp_def, tangentEval_smul, List.map_reverse]
  | succ k ih =>
    simp only [tangentSuzuki, recursiveSuzukiGenerators, List.map_append, List.map_map]
    have hscale (a : ℝ) :
        (tangentSuzuki hs k).map (fun z => tangentEval (a • z) ε) =
        (recursiveSuzukiGenerators (hs.map (fun z => tangentEval z ε)) k).map
          (fun z => a • z) := by
      rw [← ih, List.map_map]
      simp only [Function.comp_def, tangentEval_smul]
    simp only [Function.comp_def, hscale]

theorem actual_recursive_coefficient_hasDerivAt (hs : List Tangent) (k n : ℕ) :
    HasDerivAt (fun ε => suzukiSeries
      (recursiveSuzukiGenerators (hs.map (fun z => tangentEval z ε)) k) n)
      (PowerSeries.coeff n (coefficientWord (tangentSuzuki hs k))).snd 0 := by
  simpa only [tangentSuzuki_eval] using!
    tangent_coefficient_hasDerivAt (tangentSuzuki hs k) n

#print axioms tangent_pow_hasDerivAt
#print axioms tangent_coefficient_fst
#print axioms tangent_coefficient_hasDerivAt
#print axioms tangentSuzuki_eval
#print axioms actual_recursive_coefficient_hasDerivAt
end TrotterNearOppositeResearch

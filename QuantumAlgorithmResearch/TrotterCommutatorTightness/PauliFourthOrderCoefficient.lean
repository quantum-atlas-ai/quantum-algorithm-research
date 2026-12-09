module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.MatrixWordRemainders
public import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers
public import Qatlib.Concepts.TrotterFormula.GeneralOrder.TrotterCommutatorSegments
public import Qatlib.Concepts.MpsAdaptation.MpsTransfer.UnitaryMoments
public import Qatlib.Foundations.OperatorErrors.OperatorError
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic

@[expose] public section
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

/-!
# Original Pauli word: coefficients, all-r error and actual paired relative phase

Research probe for P1 and its uniform signed-time error consumers.
All coefficients are normalized Taylor coefficients. The actual recursive list
retains all twenty exponential positions in every positive segment count.
-/
noncomputable section
namespace TrotterPauliResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator

def iX : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
def iZ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
def alpha (a : ℝ) : ℝ := -1/750 + (13/1125)*a + (7/125)*a^2
def beta (a : ℝ) : ℝ := 13/1500 - (169/2250)*a + (283/3000)*a^2

/-- The exact frozen parameter satisfies the certificate's cubic relation. -/
theorem suzukiP_cubic :
    60*suzukiP^3 - 48*suzukiP^2 + 12*suzukiP - 1 = 0 := by
  nlinarith only [suzukiP_order_conditions.2.2]

/-- Rational embedding window and strictly positive X coefficient. -/
theorem suzukiP_window_and_alpha :
    (2/5 : ℝ) < suzukiP ∧ suzukiP < (5/12 : ℝ) ∧
      (3/250 : ℝ) < alpha suzukiP := by
  let a := suzukiP
  have ha : 0 < a := suzukiP_order_conditions.1
  have hc : 4*a^3 + (1-4*a)^3 = 0 := suzukiP_order_conditions.2.2
  have ha3 : 0 < a^3 := pow_pos ha 3
  have hquarter : (1/4 : ℝ) < a := by
    by_contra h
    have hle : a ≤ (1/4 : ℝ) := le_of_not_gt h
    have hbase : 0 ≤ 1-4*a := by linarith
    have hn : 0 ≤ (1-4*a)^3 := pow_nonneg hbase 3
    nlinarith only [hc, ha3, hn]
  have hcube : (4*a-1)^3 = 4*a^3 := by nlinarith only [hc]
  have hlo : (2/5 : ℝ) < a := by
    by_contra h
    have hle : a ≤ (2/5 : ℝ) := le_of_not_gt h
    have hlin : 4*a-1 ≤ (3/2 : ℝ)*a := by linarith
    have hp : (4*a-1)^3 ≤ ((3/2 : ℝ)*a)^3 := by gcongr; linarith
    nlinarith only [ha3, hcube, hp]
  have hhi : a < (5/12 : ℝ) := by
    by_contra h
    have hle : (5/12 : ℝ) ≤ a := le_of_not_gt h
    have hlin : (8/5 : ℝ)*a ≤ 4*a-1 := by linarith
    have hp : ((8/5 : ℝ)*a)^3 ≤ (4*a-1)^3 := by gcongr
    nlinarith only [ha3, hcube, hp]
  have hsq : (2/5 : ℝ)^2 < a^2 := by
    nlinarith [sq_nonneg (a-(2/5 : ℝ))]
  refine ⟨hlo, hhi, ?_⟩
  change (3/250 : ℝ) < -1/750 + (13/1125)*a + (7/125)*a^2
  nlinarith only [hlo, hsq]

def pauliBlock (a : ℝ) : List (Matrix (Fin 2) (Fin 2) ℂ) :=
  [(a/2) • iX, (a/2) • iZ, (a/2) • iZ, (a/2) • iX]

def pauliWord (a : ℝ) : List (Matrix (Fin 2) (Fin 2) ℂ) :=
  pauliBlock a ++ pauliBlock a ++ pauliBlock (1-4*a) ++
    pauliBlock a ++ pauliBlock a

/-- Exact list equality, without merging adjacent Z exponentials. -/
theorem recursive_pauli_generators :
    recursiveSuzukiGenerators [iX, iZ] 1 = pauliWord suzukiP := by
  simp [recursiveSuzukiGenerators, recursiveSuzukiScale, suzukiP,
    pauliWord, pauliBlock, smul_smul, div_eq_mul_inv]

private theorem series_cons_five (X : Matrix (Fin 2) (Fin 2) ℂ)
    (xs : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    suzukiSeries (X::xs) 5 =
      suzukiSeries xs 5 + X*suzukiSeries xs 4 +
      ((1/2 : ℝ) • X^2)*suzukiSeries xs 3 +
      ((1/6 : ℝ) • X^3)*suzukiSeries xs 2 +
      ((1/24 : ℝ) • X^4)*suzukiSeries xs 1 +
      (1/120 : ℝ) • X^5 := by
  rw [suzukiSeries, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, Nat.factorial]

#print axioms suzukiP_cubic
#print axioms suzukiP_window_and_alpha
#print axioms recursive_pauli_generators

private def qM (w x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(w:ℂ)+(z:ℂ)*Complex.I, (y:ℂ)+(x:ℂ)*Complex.I;
    -(y:ℂ)+(x:ℂ)*Complex.I, (w:ℂ)-(z:ℂ)*Complex.I]


private theorem qM_zero : qM 0 0 0 0 = 0 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [qM]

private theorem qM_one : qM 1 0 0 0 = 1 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [qM]

private theorem iX_q : iX = qM 0 1 0 0 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [qM, iX]

private theorem iZ_q : iZ = qM 0 0 0 1 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [qM, iZ]

private theorem qM_add (w x y z W X Y Z : ℝ) :
    qM w x y z + qM W X Y Z = qM (w+W) (x+X) (y+Y) (z+Z) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [qM, Complex.mul_re, Complex.mul_im] <;> ring

private theorem qM_smul (r w x y z : ℝ) :
    r • qM w x y z = qM (r*w) (r*x) (r*y) (r*z) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [qM, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im]

private theorem qM_mul (w x y z W X Y Z : ℝ) :
    qM w x y z * qM W X Y Z =
      qM (w*W-x*X-y*Y-z*Z) (w*X+x*W-y*Z+z*Y)
        (w*Y+y*W-z*X+x*Z) (w*Z+z*W-x*Y+y*X) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [qM, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> ring

private structure HasJet (xs : List (Matrix (Fin 2) (Fin 2) ℂ))
    (c1 c2 c3 c4 c5 : Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  one : suzukiSeries xs 1 = c1
  two : suzukiSeries xs 2 = c2
  three : suzukiSeries xs 3 = c3
  four : suzukiSeries xs 4 = c4
  five : suzukiSeries xs 5 = c5

private theorem jet_cons (X : Matrix (Fin 2) (Fin 2) ℂ)
    (xs : List (Matrix (Fin 2) (Fin 2) ℂ))
    (c1 c2 c3 c4 c5 : Matrix (Fin 2) (Fin 2) ℂ)
    (h : HasJet xs c1 c2 c3 c4 c5) :
    HasJet (X::xs) (c1+X) (c2+X*c1+(1/2:ℝ)•X^2)
      (c3+X*c2+((1/2:ℝ)•X^2)*c1+(1/6:ℝ)•X^3)
      (c4+X*c3+((1/2:ℝ)•X^2)*c2+((1/6:ℝ)•X^3)*c1+(1/24:ℝ)•X^4)
      (c5+X*c4+((1/2:ℝ)•X^2)*c3+((1/6:ℝ)•X^3)*c2+
        ((1/24:ℝ)•X^4)*c1+(1/120:ℝ)•X^5) := by
  rcases h with ⟨h1,h2,h3,h4,h5⟩
  constructor <;> simp [suzukiSeries_cons_one, suzukiSeries_cons_two,
    suzukiSeries_cons_three, suzukiSeries_cons_four, series_cons_five,
    h1,h2,h3,h4,h5]

/-- Apply a jet step using explicit equalities for the word and each coefficient. -/
private theorem jet_cons_of_eq (X : Matrix (Fin 2) (Fin 2) ℂ)
    {xs ys : List (Matrix (Fin 2) (Fin 2) ℂ)}
    {c1 c2 c3 c4 c5 d1 d2 d3 d4 d5 : Matrix (Fin 2) (Fin 2) ℂ}
    (h : HasJet xs c1 c2 c3 c4 c5) (hword : ys = X :: xs)
    (h1 : c1 + X = d1) (h2 : c2 + X * c1 + (1 / 2 : ℝ) • X^2 = d2)
    (h3 : c3 + X * c2 + ((1 / 2 : ℝ) • X^2) * c1 + (1 / 6 : ℝ) • X^3 = d3)
    (h4 : c4 + X * c3 + ((1 / 2 : ℝ) • X^2) * c2 + ((1 / 6 : ℝ) • X^3) * c1 +
      (1 / 24 : ℝ) • X^4 = d4)
    (h5 : c5 + X * c4 + ((1 / 2 : ℝ) • X^2) * c3 + ((1 / 6 : ℝ) • X^3) * c2 +
      ((1 / 24 : ℝ) • X^4) * c1 + (1 / 120 : ℝ) • X^5 = d5) :
    HasJet ys d1 d2 d3 d4 d5 := by
  rw [hword, ← h1, ← h2, ← h3, ← h4, ← h5]
  exact jet_cons X xs c1 c2 c3 c4 c5 h

private theorem tail20 (a : ℝ) :
    HasJet ((pauliWord a).drop 20) 0 0 0 0 0 := by
  constructor <;> norm_num [pauliWord, pauliBlock, suzukiSeries]

/-- Expand matrix powers while leaving scalar polynomials in power form. -/
private theorem matrix_pow_succ (A : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    A ^ (n + 1) = A ^ n * A := pow_succ A n

private theorem matrix_pow_zero (A : Matrix (Fin 2) (Fin 2) ℂ) : A ^ 0 = 1 := pow_zero A

private theorem qM_congr {w x y z W X Y Z : ℝ}
    (hw : w = W) (hx : x = X) (hy : y = Y) (hz : z = Z) :
    qM w x y z = qM W X Y Z := by
  rw [hw, hx, hy, hz]

private theorem tail16 (a : ℝ) :
    HasJet ((pauliWord a).drop 16)
      (qM (0) (1*a) (0) (1*a))
      (qM (-1*a^2) (0) (0) (0))
      (qM (0) ((-2/3 : ℝ)*a^3) (0) ((-1/6 : ℝ)*a^3))
      (qM ((1/3 : ℝ)*a^4) (0) (0) (0))
      (qM (0) ((2/15 : ℝ)*a^5) (0) ((1/120 : ℝ)*a^5)) := by
  have h20 := tail20 a
  have h19 : HasJet ((pauliWord a).drop 19)
      (qM (0) ((1/2 : ℝ)*a) (0) (0))
      (qM ((-1/8 : ℝ)*a^2) (0) (0) (0))
      (qM (0) ((-1/48 : ℝ)*a^3) (0) (0))
      (qM ((1/384 : ℝ)*a^4) (0) (0) (0))
      (qM (0) ((1/3840 : ℝ)*a^5) (0) (0)) := by
    refine jet_cons_of_eq ((a/2) • iX) h20 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iX_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, ← qM_zero, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h18 : HasJet ((pauliWord a).drop 18)
      (qM (0) ((1/2 : ℝ)*a) (0) ((1/2 : ℝ)*a))
      (qM ((-1/4 : ℝ)*a^2) (0) ((-1/4 : ℝ)*a^2) (0))
      (qM (0) ((-1/12 : ℝ)*a^3) (0) ((-1/12 : ℝ)*a^3))
      (qM ((1/48 : ℝ)*a^4) (0) ((1/48 : ℝ)*a^4) (0))
      (qM (0) ((1/240 : ℝ)*a^5) (0) ((1/240 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iZ) h19 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iZ_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h17 : HasJet ((pauliWord a).drop 17)
      (qM (0) ((1/2 : ℝ)*a) (0) (1*a))
      (qM ((-5/8 : ℝ)*a^2) (0) ((-1/2 : ℝ)*a^2) (0))
      (qM (0) ((-13/48 : ℝ)*a^3) (0) ((-7/24 : ℝ)*a^3))
      (qM ((41/384 : ℝ)*a^4) (0) ((5/48 : ℝ)*a^4) (0))
      (qM (0) ((121/3840 : ℝ)*a^5) (0) ((61/1920 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iZ) h18 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iZ_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h16 : HasJet ((pauliWord a).drop 16)
      (qM (0) (1*a) (0) (1*a))
      (qM (-1*a^2) (0) (0) (0))
      (qM (0) ((-2/3 : ℝ)*a^3) (0) ((-1/6 : ℝ)*a^3))
      (qM ((1/3 : ℝ)*a^4) (0) (0) (0))
      (qM (0) ((2/15 : ℝ)*a^5) (0) ((1/120 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iX) h17 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iX_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  exact h16

private theorem tail12 (a : ℝ) :
    HasJet ((pauliWord a).drop 12)
      (qM (0) (2*a) (0) (2*a))
      (qM (-4*a^2) (0) (0) (0))
      (qM (0) ((-10/3 : ℝ)*a^3) (0) ((-7/3 : ℝ)*a^3))
      (qM ((10/3 : ℝ)*a^4) (0) (0) (0))
      (qM (0) ((34/15 : ℝ)*a^5) (0) ((61/60 : ℝ)*a^5)) := by
  have h16 := tail16 a
  have h15 : HasJet ((pauliWord a).drop 15)
      (qM (0) ((3/2 : ℝ)*a) (0) (1*a))
      (qM ((-13/8 : ℝ)*a^2) (0) ((1/2 : ℝ)*a^2) (0))
      (qM (0) ((-21/16 : ℝ)*a^3) (0) ((-7/24 : ℝ)*a^3))
      (qM ((313/384 : ℝ)*a^4) (0) ((-5/48 : ℝ)*a^4) (0))
      (qM (0) ((521/1280 : ℝ)*a^5) (0) ((61/1920 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iX) h16 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iX_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h14 : HasJet ((pauliWord a).drop 14)
      (qM (0) ((3/2 : ℝ)*a) (0) ((3/2 : ℝ)*a))
      (qM ((-9/4 : ℝ)*a^2) (0) ((-1/4 : ℝ)*a^2) (0))
      (qM (0) ((-5/4 : ℝ)*a^3) (0) ((-5/4 : ℝ)*a^3))
      (qM ((19/16 : ℝ)*a^4) (0) ((25/48 : ℝ)*a^4) (0))
      (qM (0) ((41/80 : ℝ)*a^5) (0) ((41/80 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iZ) h15 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iZ_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h13 : HasJet ((pauliWord a).drop 13)
      (qM (0) ((3/2 : ℝ)*a) (0) (2*a))
      (qM ((-25/8 : ℝ)*a^2) (0) (-1*a^2) (0))
      (qM (0) ((-25/16 : ℝ)*a^3) (0) ((-31/12 : ℝ)*a^3))
      (qM ((817/384 : ℝ)*a^4) (0) ((29/24 : ℝ)*a^4) (0))
      (qM (0) ((1201/1280 : ℝ)*a^5) (0) ((1261/960 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iZ) h14 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iZ_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h12 : HasJet ((pauliWord a).drop 12)
      (qM (0) (2*a) (0) (2*a))
      (qM (-4*a^2) (0) (0) (0))
      (qM (0) ((-10/3 : ℝ)*a^3) (0) ((-7/3 : ℝ)*a^3))
      (qM ((10/3 : ℝ)*a^4) (0) (0) (0))
      (qM (0) ((34/15 : ℝ)*a^5) (0) ((61/60 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iX) h13 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iX_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  exact h12

private theorem tail8 (a : ℝ) :
    HasJet ((pauliWord a).drop 8)
      (qM (0) (1 + -2*a) (0) (1 + -2*a))
      (qM (-1 + 4*a + -4*a^2) (0) (0) (0))
      (qM (0) ((-2/3 : ℝ) + 6*a + -20*a^2 + (70/3 : ℝ)*a^3) (0) ((-1/6 : ℝ) + 4*a^2 + (-23/3 : ℝ)*a^3))
      (qM ((1/3 : ℝ) + (-11/3 : ℝ)*a + 16*a^2 + (-95/3 : ℝ)*a^3 + (70/3 : ℝ)*a^4) (0) (-1*a + 12*a^2 + -47*a^3 + 60*a^4) (0))
      (qM (0) ((2/15 : ℝ) + -2*a + (40/3 : ℝ)*a^2 + -50*a^3 + (314/3 : ℝ)*a^4 + (-1414/15 : ℝ)*a^5) (0) ((1/120 : ℝ) + (1/2 : ℝ)*a + (-26/3 : ℝ)*a^2 + 53*a^3 + (-430/3 : ℝ)*a^4 + (8669/60 : ℝ)*a^5)) := by
  have h12 := tail12 a
  have h11 : HasJet ((pauliWord a).drop 11)
      (qM (0) ((1/2 : ℝ)) (0) (2*a))
      (qM ((-1/8 : ℝ) + -2*a^2) (0) (1*a + -4*a^2) (0))
      (qM (0) ((-1/48 : ℝ) + -1*a^2 + 2*a^3) (0) ((-1/4 : ℝ)*a + 2*a^2 + (-19/3 : ℝ)*a^3))
      (qM ((1/384 : ℝ) + (1/4 : ℝ)*a^2 + -1*a^3 + (8/3 : ℝ)*a^4) (0) ((-1/24 : ℝ)*a + (1/2 : ℝ)*a^2 + (-19/6 : ℝ)*a^3 + (22/3 : ℝ)*a^4) (0))
      (qM (0) ((1/3840 : ℝ) + (1/24 : ℝ)*a^2 + (-1/4 : ℝ)*a^3 + (4/3 : ℝ)*a^4 + -2*a^5) (0) ((1/192 : ℝ)*a + (-1/12 : ℝ)*a^2 + (19/24 : ℝ)*a^3 + (-11/3 : ℝ)*a^4 + (421/60 : ℝ)*a^5)) := by
    refine jet_cons_of_eq (((1-4*a)/2) • iX) h12 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iX_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h10 : HasJet ((pauliWord a).drop 10)
      (qM (0) ((1/2 : ℝ)) (0) ((1/2 : ℝ)))
      (qM ((-1/4 : ℝ)) (0) ((-1/4 : ℝ) + 2*a + -4*a^2) (0))
      (qM (0) ((-1/12 : ℝ) + 1*a + -6*a^2 + 10*a^3) (0) ((-1/12 : ℝ) + 2*a^2 + -5*a^3))
      (qM ((1/48 : ℝ) + -1*a^2 + (11/2 : ℝ)*a^3 + -8*a^4) (0) ((1/48 : ℝ) + (-1/3 : ℝ)*a + 3*a^2 + (-77/6 : ℝ)*a^3 + (58/3 : ℝ)*a^4) (0))
      (qM (0) ((1/240 : ℝ) + (-1/12 : ℝ)*a + 1*a^2 + (-77/12 : ℝ)*a^3 + 21*a^4 + -26*a^5) (0) ((1/240 : ℝ) + (-1/3 : ℝ)*a^2 + (11/4 : ℝ)*a^3 + (-29/3 : ℝ)*a^4 + (51/4 : ℝ)*a^5)) := by
    refine jet_cons_of_eq (((1-4*a)/2) • iZ) h11 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iZ_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h9 : HasJet ((pauliWord a).drop 9)
      (qM (0) ((1/2 : ℝ)) (0) (1 + -2*a))
      (qM ((-5/8 : ℝ) + 2*a + -2*a^2) (0) ((-1/2 : ℝ) + 3*a + -4*a^2) (0))
      (qM (0) ((-13/48 : ℝ) + 3*a + -13*a^2 + 18*a^3) (0) ((-7/24 : ℝ) + (5/4 : ℝ)*a + (-11/3 : ℝ)*a^3))
      (qM ((41/384 : ℝ) + (-7/12 : ℝ)*a + (-3/4 : ℝ)*a^2 + (32/3 : ℝ)*a^3 + (-52/3 : ℝ)*a^4) (0) ((5/48 : ℝ) + (-13/8 : ℝ)*a + (23/2 : ℝ)*a^2 + (-77/2 : ℝ)*a^3 + (142/3 : ℝ)*a^4) (0))
      (qM (0) ((121/3840 : ℝ) + (-5/8 : ℝ)*a + (145/24 : ℝ)*a^2 + (-127/4 : ℝ)*a^3 + (256/3 : ℝ)*a^4 + -90*a^5) (0) ((61/1920 : ℝ) + (-41/192 : ℝ)*a + (-1/2 : ℝ)*a^2 + (223/24 : ℝ)*a^3 + -33*a^4 + (2309/60 : ℝ)*a^5)) := by
    refine jet_cons_of_eq (((1-4*a)/2) • iZ) h10 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iZ_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h8 : HasJet ((pauliWord a).drop 8)
      (qM (0) (1 + -2*a) (0) (1 + -2*a))
      (qM (-1 + 4*a + -4*a^2) (0) (0) (0))
      (qM (0) ((-2/3 : ℝ) + 6*a + -20*a^2 + (70/3 : ℝ)*a^3) (0) ((-1/6 : ℝ) + 4*a^2 + (-23/3 : ℝ)*a^3))
      (qM ((1/3 : ℝ) + (-11/3 : ℝ)*a + 16*a^2 + (-95/3 : ℝ)*a^3 + (70/3 : ℝ)*a^4) (0) (-1*a + 12*a^2 + -47*a^3 + 60*a^4) (0))
      (qM (0) ((2/15 : ℝ) + -2*a + (40/3 : ℝ)*a^2 + -50*a^3 + (314/3 : ℝ)*a^4 + (-1414/15 : ℝ)*a^5) (0) ((1/120 : ℝ) + (1/2 : ℝ)*a + (-26/3 : ℝ)*a^2 + 53*a^3 + (-430/3 : ℝ)*a^4 + (8669/60 : ℝ)*a^5)) := by
    refine jet_cons_of_eq (((1-4*a)/2) • iX) h9 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iX_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  exact h8

private theorem tail4 (a : ℝ) :
    HasJet ((pauliWord a).drop 4)
      (qM (0) (1 + -1*a) (0) (1 + -1*a))
      (qM (-1 + 2*a + -1*a^2) (0) (0) (0))
      (qM (0) ((-2/3 : ℝ) + 5*a + -17*a^2 + (62/3 : ℝ)*a^3) (0) ((-1/6 : ℝ) + -1*a + 7*a^2 + (-59/6 : ℝ)*a^3))
      (qM ((1/3 : ℝ) + (-17/6 : ℝ)*a + 11*a^2 + (-113/6 : ℝ)*a^3 + (31/3 : ℝ)*a^4) (0) ((-1/2 : ℝ)*a + 6*a^2 + (-47/2 : ℝ)*a^3 + 30*a^4) (0))
      (qM (0) ((2/15 : ℝ) + (-5/3 : ℝ)*a + (28/3 : ℝ)*a^2 + (-82/3 : ℝ)*a^3 + (131/3 : ℝ)*a^4 + (-482/15 : ℝ)*a^5) (0) ((1/120 : ℝ) + (5/6 : ℝ)*a + (-67/6 : ℝ)*a^2 + (343/6 : ℝ)*a^3 + (-397/3 : ℝ)*a^4 + (13859/120 : ℝ)*a^5)) := by
  have h8 := tail8 a
  have h7 : HasJet ((pauliWord a).drop 7)
      (qM (0) (1 + (-3/2 : ℝ)*a) (0) (1 + -2*a))
      (qM (-1 + (7/2 : ℝ)*a + (-25/8 : ℝ)*a^2) (0) ((1/2 : ℝ)*a + -1*a^2) (0))
      (qM (0) ((-2/3 : ℝ) + (11/2 : ℝ)*a + (-145/8 : ℝ)*a^2 + (345/16 : ℝ)*a^3) (0) ((-1/6 : ℝ) + (31/8 : ℝ)*a^2 + (-89/12 : ℝ)*a^3))
      (qM ((1/3 : ℝ) + (-10/3 : ℝ)*a + (105/8 : ℝ)*a^2 + (-1063/48 : ℝ)*a^3 + (4657/384 : ℝ)*a^4) (0) ((-13/12 : ℝ)*a + 12*a^2 + (-2161/48 : ℝ)*a^3 + (1349/24 : ℝ)*a^4) (0))
      (qM (0) ((2/15 : ℝ) + (-11/6 : ℝ)*a + (139/12 : ℝ)*a^2 + (-2051/48 : ℝ)*a^3 + (35041/384 : ℝ)*a^4 + (-109361/1280 : ℝ)*a^5) (0) ((1/120 : ℝ) + (1/2 : ℝ)*a + (-391/48 : ℝ)*a^2 + 47*a^3 + (-46207/384 : ℝ)*a^4 + (110819/960 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iX) h8 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iX_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h6 : HasJet ((pauliWord a).drop 6)
      (qM (0) (1 + (-3/2 : ℝ)*a) (0) (1 + (-3/2 : ℝ)*a))
      (qM (-1 + 3*a + (-9/4 : ℝ)*a^2) (0) ((-1/4 : ℝ)*a^2) (0))
      (qM (0) ((-2/3 : ℝ) + (11/2 : ℝ)*a + -18*a^2 + (85/4 : ℝ)*a^3) (0) ((-1/6 : ℝ) + (-1/2 : ℝ)*a + (11/2 : ℝ)*a^2 + (-35/4 : ℝ)*a^3))
      (qM ((1/3 : ℝ) + (-13/4 : ℝ)*a + (53/4 : ℝ)*a^2 + (-49/2 : ℝ)*a^3 + (259/16 : ℝ)*a^4) (0) ((-3/4 : ℝ)*a + (37/4 : ℝ)*a^2 + -36*a^3 + (2185/48 : ℝ)*a^4) (0))
      (qM (0) ((2/15 : ℝ) + (-11/6 : ℝ)*a + (89/8 : ℝ)*a^2 + (-449/12 : ℝ)*a^3 + 71*a^4 + (-4801/80 : ℝ)*a^5) (0) ((1/120 : ℝ) + (2/3 : ℝ)*a + (-235/24 : ℝ)*a^2 + (643/12 : ℝ)*a^3 + (-3167/24 : ℝ)*a^4 + (9799/80 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iZ) h7 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iZ_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h5 : HasJet ((pauliWord a).drop 5)
      (qM (0) (1 + (-3/2 : ℝ)*a) (0) (1 + -1*a))
      (qM (-1 + (5/2 : ℝ)*a + (-13/8 : ℝ)*a^2) (0) ((-1/2 : ℝ)*a + (1/2 : ℝ)*a^2) (0))
      (qM (0) ((-2/3 : ℝ) + (11/2 : ℝ)*a + (-145/8 : ℝ)*a^2 + (341/16 : ℝ)*a^3) (0) ((-1/6 : ℝ) + -1*a + (55/8 : ℝ)*a^2 + (-233/24 : ℝ)*a^3))
      (qM ((1/3 : ℝ) + (-19/6 : ℝ)*a + (109/8 : ℝ)*a^2 + (-1325/48 : ℝ)*a^3 + (7993/384 : ℝ)*a^4) (0) ((-5/12 : ℝ)*a + (13/2 : ℝ)*a^2 + (-1295/48 : ℝ)*a^3 + (1675/48 : ℝ)*a^4) (0))
      (qM (0) ((2/15 : ℝ) + (-11/6 : ℝ)*a + (65/6 : ℝ)*a^2 + (-1607/48 : ℝ)*a^3 + (21217/384 : ℝ)*a^4 + (-51081/1280 : ℝ)*a^5) (0) ((1/120 : ℝ) + (5/6 : ℝ)*a + (-547/48 : ℝ)*a^2 + (1447/24 : ℝ)*a^3 + (-55663/384 : ℝ)*a^4 + (252899/1920 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iZ) h6 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iZ_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h4 : HasJet ((pauliWord a).drop 4)
      (qM (0) (1 + -1*a) (0) (1 + -1*a))
      (qM (-1 + 2*a + -1*a^2) (0) (0) (0))
      (qM (0) ((-2/3 : ℝ) + 5*a + -17*a^2 + (62/3 : ℝ)*a^3) (0) ((-1/6 : ℝ) + -1*a + 7*a^2 + (-59/6 : ℝ)*a^3))
      (qM ((1/3 : ℝ) + (-17/6 : ℝ)*a + 11*a^2 + (-113/6 : ℝ)*a^3 + (31/3 : ℝ)*a^4) (0) ((-1/2 : ℝ)*a + 6*a^2 + (-47/2 : ℝ)*a^3 + 30*a^4) (0))
      (qM (0) ((2/15 : ℝ) + (-5/3 : ℝ)*a + (28/3 : ℝ)*a^2 + (-82/3 : ℝ)*a^3 + (131/3 : ℝ)*a^4 + (-482/15 : ℝ)*a^5) (0) ((1/120 : ℝ) + (5/6 : ℝ)*a + (-67/6 : ℝ)*a^2 + (343/6 : ℝ)*a^3 + (-397/3 : ℝ)*a^4 + (13859/120 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iX) h5 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iX_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  exact h4

private theorem tail0 (a : ℝ) :
    HasJet ((pauliWord a).drop 0)
      (qM (0) (1) (0) (1))
      (qM (-1) (0) (0) (0))
      (qM (0) ((-2/3 : ℝ) + 4*a + -16*a^2 + 20*a^3) (0) ((-1/6 : ℝ) + -2*a + 8*a^2 + -10*a^3))
      (qM ((1/3 : ℝ) + -2*a + 8*a^2 + -10*a^3) (0) (0) (0))
      (qM (0) ((2/15 : ℝ) + (-4/3 : ℝ)*a + (20/3 : ℝ)*a^2 + (-44/3 : ℝ)*a^3 + (52/3 : ℝ)*a^4 + -12*a^5) (0) ((1/120 : ℝ) + (7/6 : ℝ)*a + (-40/3 : ℝ)*a^2 + (190/3 : ℝ)*a^3 + (-404/3 : ℝ)*a^4 + (211/2 : ℝ)*a^5)) := by
  have h4 := tail4 a
  have h3 : HasJet ((pauliWord a).drop 3)
      (qM (0) (1 + (-1/2 : ℝ)*a) (0) (1 + -1*a))
      (qM (-1 + (3/2 : ℝ)*a + (-5/8 : ℝ)*a^2) (0) ((1/2 : ℝ)*a + (-1/2 : ℝ)*a^2) (0))
      (qM (0) ((-2/3 : ℝ) + (9/2 : ℝ)*a + (-129/8 : ℝ)*a^2 + (973/48 : ℝ)*a^3) (0) ((-1/6 : ℝ) + -1*a + (55/8 : ℝ)*a^2 + (-233/24 : ℝ)*a^3))
      (qM ((1/3 : ℝ) + (-5/2 : ℝ)*a + (69/8 : ℝ)*a^2 + (-169/16 : ℝ)*a^3 + (41/384 : ℝ)*a^4) (0) ((-7/12 : ℝ)*a + (11/2 : ℝ)*a^2 + (-961/48 : ℝ)*a^3 + (1205/48 : ℝ)*a^4) (0))
      (qM (0) ((2/15 : ℝ) + (-3/2 : ℝ)*a + 8*a^2 + (-359/16 : ℝ)*a^3 + (4651/128 : ℝ)*a^4 + (-113401/3840 : ℝ)*a^5) (0) ((1/120 : ℝ) + (5/6 : ℝ)*a + (-523/48 : ℝ)*a^2 + (1303/24 : ℝ)*a^3 + (-46639/384 : ℝ)*a^4 + (195299/1920 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iX) h4 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iX_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h2 : HasJet ((pauliWord a).drop 2)
      (qM (0) (1 + (-1/2 : ℝ)*a) (0) (1 + (-1/2 : ℝ)*a))
      (qM (-1 + 1*a + (-1/4 : ℝ)*a^2) (0) ((-1/4 : ℝ)*a^2) (0))
      (qM (0) ((-2/3 : ℝ) + (9/2 : ℝ)*a + -16*a^2 + (241/12 : ℝ)*a^3) (0) ((-1/6 : ℝ) + (-3/2 : ℝ)*a + (15/2 : ℝ)*a^2 + (-119/12 : ℝ)*a^3))
      (qM ((1/3 : ℝ) + (-29/12 : ℝ)*a + (37/4 : ℝ)*a^2 + (-85/6 : ℝ)*a^3 + (241/48 : ℝ)*a^4) (0) ((-1/4 : ℝ)*a + (13/4 : ℝ)*a^2 + -12*a^3 + (721/48 : ℝ)*a^4) (0))
      (qM (0) ((2/15 : ℝ) + (-3/2 : ℝ)*a + (187/24 : ℝ)*a^2 + (-81/4 : ℝ)*a^3 + (85/3 : ℝ)*a^4 + (-4681/240 : ℝ)*a^5) (0) ((1/120 : ℝ) + 1*a + (-97/8 : ℝ)*a^2 + (235/4 : ℝ)*a^3 + (-1021/8 : ℝ)*a^4 + (24719/240 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iZ) h3 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iZ_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h1 : HasJet ((pauliWord a).drop 1)
      (qM (0) (1 + (-1/2 : ℝ)*a) (0) (1))
      (qM (-1 + (1/2 : ℝ)*a + (-1/8 : ℝ)*a^2) (0) ((-1/2 : ℝ)*a) (0))
      (qM (0) ((-2/3 : ℝ) + (9/2 : ℝ)*a + (-129/8 : ℝ)*a^2 + (961/48 : ℝ)*a^3) (0) ((-1/6 : ℝ) + -2*a + (63/8 : ℝ)*a^2 + -10*a^3))
      (qM ((1/3 : ℝ) + (-7/3 : ℝ)*a + (81/8 : ℝ)*a^2 + (-865/48 : ℝ)*a^3 + (3841/384 : ℝ)*a^4) (0) ((1/12 : ℝ)*a + 1*a^2 + (-191/48 : ℝ)*a^3 + 5*a^4) (0))
      (qM (0) ((2/15 : ℝ) + (-3/2 : ℝ)*a + (31/4 : ℝ)*a^2 + (-307/16 : ℝ)*a^3 + (3115/128 : ℝ)*a^4 + (-55681/3840 : ℝ)*a^5) (0) ((1/120 : ℝ) + (7/6 : ℝ)*a + (-213/16 : ℝ)*a^2 + (763/12 : ℝ)*a^3 + (-17365/128 : ℝ)*a^4 + (427/4 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iZ) h2 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iZ_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  have h0 : HasJet ((pauliWord a).drop 0)
      (qM (0) (1) (0) (1))
      (qM (-1) (0) (0) (0))
      (qM (0) ((-2/3 : ℝ) + 4*a + -16*a^2 + 20*a^3) (0) ((-1/6 : ℝ) + -2*a + 8*a^2 + -10*a^3))
      (qM ((1/3 : ℝ) + -2*a + 8*a^2 + -10*a^3) (0) (0) (0))
      (qM (0) ((2/15 : ℝ) + (-4/3 : ℝ)*a + (20/3 : ℝ)*a^2 + (-44/3 : ℝ)*a^3 + (52/3 : ℝ)*a^4 + -12*a^5) (0) ((1/120 : ℝ) + (7/6 : ℝ)*a + (-40/3 : ℝ)*a^2 + (190/3 : ℝ)*a^3 + (-404/3 : ℝ)*a^4 + (211/2 : ℝ)*a^5)) := by
    refine jet_cons_of_eq ((a/2) • iX) h1 rfl ?_ ?_ ?_ ?_ ?_
    all_goals simp only [iX_q, qM_smul, matrix_pow_succ, matrix_pow_zero,
      ← qM_one, qM_mul, qM_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul]
    all_goals refine qM_congr ?_ ?_ ?_ ?_ <;> ring
  exact h0

/-- The normalized coefficient, on the original recursive twenty-factor word. -/
theorem actual_pauli_fifth_coefficient :
    suzukiSeries (recursiveSuzukiGenerators [iX, iZ] 1) 5 -
      (1/120 : ℝ) • (iX+iZ)^5 =
        alpha suzukiP • iX + beta suzukiP • iZ := by
  have hp3 : suzukiP^3 = 1/60-suzukiP/5+(4/5)*suzukiP^2 := by
    linear_combination (1/60 : ℝ)*suzukiP_cubic
  have hp4 : suzukiP^4 = 1/75-(43/300)*suzukiP+(11/25)*suzukiP^2 := by
    linear_combination suzukiP*hp3+(4/5 : ℝ)*hp3
  have hp5 : suzukiP^5 = 11/1500-(28/375)*suzukiP+(313/1500)*suzukiP^2 := by
    linear_combination suzukiP*hp4+(11/25 : ℝ)*hp3
  rw [recursive_pauli_generators]
  have h := (tail0 suzukiP).five
  simp only [List.drop_zero] at h
  rw [h]
  ext i j : 2
  all_goals fin_cases i <;> fin_cases j
  all_goals apply Complex.ext
  all_goals norm_num [qM, iX, iZ, alpha, beta, Matrix.mul_apply,
    Fin.sum_univ_two, pow_succ, Matrix.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.mul_im]
  all_goals ring_nf
  all_goals simp only [hp3, hp4, hp5]
  all_goals ring

/-- All earlier normalized coefficients agree with the same exact evolution. -/
theorem actual_pauli_low_coefficients (n : ℕ) (hn : n ≤ 4) :
    suzukiSeries (recursiveSuzukiGenerators [iX, iZ] 1) n =
      ((n.factorial : ℝ)⁻¹) • (iX+iZ)^n := by
  have h := recursive_suzuki_all_even_order_coefficients (Fin 2) [iX, iZ] 1 n
    (by omega)
  simpa only [List.sum_cons, List.sum_nil, add_zero] using h

/-- One entry already witnesses the nonzero leading error. -/
theorem actual_pauli_leading_entry :
    ((suzukiSeries (recursiveSuzukiGenerators [iX, iZ] 1) 5 -
      (1/120 : ℝ) • (iX+iZ)^5) 0 1).im = alpha suzukiP := by
  rw [actual_pauli_fifth_coefficient]
  norm_num [iX, iZ, Matrix.smul_apply, smul_eq_mul]

theorem actual_pauli_fifth_ne_zero :
    suzukiSeries (recursiveSuzukiGenerators [iX, iZ] 1) 5 -
      (1/120 : ℝ) • (iX+iZ)^5 ≠ 0 := by
  intro hz
  have he := actual_pauli_leading_entry
  rw [hz] at he
  norm_num at he
  linarith [suzukiP_window_and_alpha.2.2]

theorem actual_pauli_fifth_norm_pos :
    0 < ‖suzukiSeries (recursiveSuzukiGenerators [iX, iZ] 1) 5 -
      (1/120 : ℝ) • (iX+iZ)^5‖ :=
  norm_pos_iff.mpr actual_pauli_fifth_ne_zero

/-- Exact L2 operator norm of a real linear Pauli combination, squared. -/
theorem pauli_linear_norm_sq (x z : ℝ) :
    ‖x • iX + z • iZ‖^2 = x^2+z^2 := by
  have hm : (x • iX + z • iZ)ᴴ * (x • iX + z • iZ) =
      (x^2+z^2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [iX, iZ, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        pow_succ, Complex.mul_re, Complex.mul_im] <;> ring
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (x • iX + z • iZ)
  rw [hm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), norm_one, mul_one] at hn
  nlinarith only [hn]

/-- The nonzero certificate has an explicit bound in the same operator norm. -/
theorem actual_pauli_fifth_norm_lower :
    (3/250 : ℝ) <
      ‖suzukiSeries (recursiveSuzukiGenerators [iX, iZ] 1) 5 -
        (1/120 : ℝ) • (iX+iZ)^5‖ := by
  rw [actual_pauli_fifth_coefficient]
  have hs := pauli_linear_norm_sq (alpha suzukiP) (beta suzukiP)
  have hn := norm_nonneg (alpha suzukiP • iX + beta suzukiP • iZ)
  have ha := suzukiP_window_and_alpha.2.2
  nlinarith [sq_nonneg (beta suzukiP)]

-- Independent literal consumer: original generator matrices and the 5! convention.
example :
    suzukiSeries (recursiveSuzukiGenerators
      [!![0, Complex.I; Complex.I, 0], !![Complex.I, 0; 0, -Complex.I]] 1) 5 -
      ((Nat.factorial 5 : ℝ)⁻¹) •
        ((!![0, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
          !![Complex.I, 0; 0, -Complex.I])^5 =
      (-1/750+(13/1125)*suzukiP+(7/125)*suzukiP^2) •
        (!![0, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
      (13/1500-(169/2250)*suzukiP+(283/3000)*suzukiP^2) •
        !![Complex.I, 0; 0, -Complex.I] := by
  simpa [iX, iZ, alpha, beta, Nat.factorial] using actual_pauli_fifth_coefficient

#check @pauli_linear_norm_sq
#check @actual_pauli_fifth_norm_lower
#print axioms pauli_linear_norm_sq
#print axioms actual_pauli_fifth_norm_lower

-- Full public types and allowed-axiom closures are part of the probe output.
#check @actual_pauli_fifth_coefficient
#check @actual_pauli_low_coefficients
#check @actual_pauli_fifth_ne_zero
#check @actual_pauli_fifth_norm_pos
#print axioms actual_pauli_fifth_coefficient
#print axioms actual_pauli_low_coefficients
#print axioms actual_pauli_leading_entry
#print axioms actual_pauli_fifth_ne_zero
#print axioms actual_pauli_fifth_norm_pos


-- Sixth-round actual-error continuation: convergent tails start at degree six.
variable {I : Type} [Fintype I] [DecidableEq I]

#print axioms matching_four_sixth_remainder

/-- Both actual Pauli generators have L2 operator norm one. -/
theorem pauli_generator_norms : ‖iX‖ = (1 : ℝ) ∧ ‖iZ‖ = (1 : ℝ) := by
  have hx := pauli_linear_norm_sq 1 0
  have hz := pauli_linear_norm_sq 0 1
  norm_num at hx hz
  constructor
  · rcases hx with hx | hx <;> linarith [norm_nonneg iX]
  · rcases hz with hz | hz <;> linarith [norm_nonneg iZ]

/-- The mass counts all twenty positions, including the negative central block. -/
theorem actual_pauli_mass :
    suzukiMass (recursiveSuzukiGenerators [iX,iZ] 1) = 16*suzukiP-2 := by
  have ha := suzukiP_window_and_alpha.1
  have habs : |suzukiP/2| = suzukiP/2 := abs_of_pos (by linarith)
  have hcentral : |(1-4*suzukiP)/2| = (4*suzukiP-1)/2 := by
    rw [abs_of_neg (by linarith : (1-4*suzukiP)/2 < 0)]
    ring
  rw [recursive_pauli_generators]
  simp only [pauliWord, pauliBlock, suzukiMass, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_smul,
    Real.norm_eq_abs, pauli_generator_norms.1, pauli_generator_norms.2,
    habs, hcentral]
  ring

/-- The normalized fifth error coefficient already certified by P1. -/
def pauliFifthError : Matrix (Fin 2) (Fin 2) ℂ :=
  suzukiSeries (recursiveSuzukiGenerators [iX,iZ] 1) 5 -
    (1/120 : ℝ) • (iX+iZ)^5

/-- Genuine sixth-order remainder on the original twenty-position word.
No fifth-order matching or derivative-to-coefficient replacement is used. -/
theorem actual_pauli_sixth_remainder (t : ℝ) (ht : |t| ≤ 1/5000) :
    ‖suzukiExponentialWord (recursiveSuzukiGenerators [iX,iZ] 1) t -
      NormedSpace.exp (t • (iX+iZ)) - t^5 • pauliFifthError‖ ≤ 15*|t|^6 := by
  have hx : suzukiMass (recursiveSuzukiGenerators [iX,iZ] 1) ≤ 14/3 := by
    rw [actual_pauli_mass]
    linarith [suzukiP_window_and_alpha.2.1]
  have hy : suzukiMass [iX+iZ] ≤ 2 := by
    change ‖iX+iZ‖+0 ≤ 2
    have h := norm_add_le iX iZ
    rw [pauli_generator_norms.1, pauli_generator_norms.2] at h
    linarith
  have hc : ∀ n : ℕ, n ≤ 4 →
      suzukiSeries (recursiveSuzukiGenerators [iX,iZ] 1) n = suzukiSeries [iX+iZ] n := by
    intro n hn
    rw [actual_pauli_low_coefficients n hn, suzukiSeries_singleton]
  have h := matching_four_sixth_small _ _ hc hx hy t ht
  simpa [suzukiExponentialWord, suzukiSeries_singleton, Nat.factorial, pauliFifthError] using h

#print axioms matching_four_sixth_small
#print axioms pauli_generator_norms
#print axioms actual_pauli_mass
#print axioms actual_pauli_sixth_remainder

#print axioms sixth_remainder_two_sided

/-- Local two-sided error on the literal original Pauli product word. -/
theorem actual_pauli_local_two_sided (t : ℝ) (ht : |t| ≤ 1/5000) :
    (3/4 : ℝ)*‖pauliFifthError‖*|t|^5 ≤
      ‖suzukiExponentialWord (recursiveSuzukiGenerators [iX,iZ] 1) t -
        NormedSpace.exp (t • (iX+iZ))‖ ∧
    ‖suzukiExponentialWord (recursiveSuzukiGenerators [iX,iZ] 1) t -
        NormedSpace.exp (t • (iX+iZ))‖ ≤ (5/4 : ℝ)*‖pauliFifthError‖*|t|^5 := by
  apply sixth_remainder_two_sided _ _ t ht
  · exact actual_pauli_fifth_norm_lower
  · exact actual_pauli_sixth_remainder t ht

/-- Numerical nonzero-error witness, including both signs and the zero endpoint. -/
theorem actual_pauli_local_lower (t : ℝ) (ht : |t| ≤ 1/5000) :
    (9/1000 : ℝ)*|t|^5 ≤
      ‖suzukiExponentialWord (recursiveSuzukiGenerators [iX,iZ] 1) t -
        NormedSpace.exp (t • (iX+iZ))‖ := by
  have hc : (3/250 : ℝ) < ‖pauliFifthError‖ := actual_pauli_fifth_norm_lower
  calc
    _ ≤ (3/4 : ℝ)*‖pauliFifthError‖*|t|^5 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := (actual_pauli_local_two_sided t ht).1

-- Literal original-generator consumer, with the true product and exact evolution.
example (t : ℝ) (ht : |t| ≤ 1/5000) :
    (9/1000 : ℝ)*|t|^5 ≤
      ‖suzukiExponentialWord (recursiveSuzukiGenerators
        [!![0, Complex.I; Complex.I, 0], !![Complex.I, 0; 0, -Complex.I]] 1) t -
        NormedSpace.exp (t •
          ((!![0, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
            !![Complex.I, 0; 0, -Complex.I]))‖ := by
  simpa only [iX, iZ] using actual_pauli_local_lower t ht

#check @matching_four_sixth_remainder
#check @actual_pauli_sixth_remainder
#check @actual_pauli_local_two_sided
#check @actual_pauli_local_lower
#print axioms actual_pauli_local_two_sided
#print axioms actual_pauli_local_lower

-- All-r continuation, with matrix-centered transport.

#print axioms contraction_power_centered
#print axioms centered_power_small
#print axioms centered_power_two_sided

/-- All positive segment counts, on the original word and the same total-time window. -/
theorem actual_pauli_segmented_two_sided (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/5000) :
    (3/4 : ℝ)*(‖pauliFifthError‖*|t|^5/(r : ℝ)^4) ≤
      ‖suzukiExponentialWord (recursiveSuzukiGenerators [iX,iZ] 1) (t/r)^r -
        NormedSpace.exp (t • (iX+iZ))‖ ∧
    ‖suzukiExponentialWord (recursiveSuzukiGenerators [iX,iZ] 1) (t/r)^r -
        NormedSpace.exp (t • (iX+iZ))‖ ≤
      (5/4 : ℝ)*(‖pauliFifthError‖*|t|^5/(r : ℝ)^4) := by
  let xs := recursiveSuzukiGenerators [iX,iZ] 1
  let H := iX+iZ
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hstep : |t/(r : ℝ)| ≤ 1/5000 := by
    rw [abs_div, abs_of_pos hrR]
    exact (div_le_self (abs_nonneg _) hr1).trans ht
  have htotal : (r : ℝ)*|t/(r : ℝ)| ≤ 1/5000 := by
    rw [abs_div, abs_of_pos hrR, mul_div_cancel₀ _ (ne_of_gt hrR)]
    exact ht
  have hX : iXᴴ = -iX := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> norm_num [iX, Matrix.conjTranspose_apply]
  have hZ : iZᴴ = -iZ := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> norm_num [iZ, Matrix.conjTranspose_apply]
  have hH : Hᴴ = -H := by
    dsimp [H]
    rw [Matrix.conjTranspose_add, hX, hZ]
    abel
  have hxs : ∀ X ∈ xs, Xᴴ = -X := by
    apply recursiveSuzukiGenerators_antiHermitian
    intro X hmem
    simp at hmem
    rcases hmem with rfl | rfl
    · exact hX
    · exact hZ
  have hU := l2_norm_unitary_le_one (pf_word_unitary xs (t/r) hxs)
  have hV := l2_norm_unitary_le_one (general_trotter_exp_unitary H (t/r) hH)
  have hx : suzukiMass xs ≤ 14/3 := by
    dsimp [xs]
    rw [actual_pauli_mass]
    linarith [suzukiP_window_and_alpha.2.1]
  have hy : suzukiMass [H] ≤ 2 := by
    change ‖iX+iZ‖+0 ≤ 2
    have h := norm_add_le iX iZ
    rw [pauli_generator_norms.1, pauli_generator_norms.2] at h
    linarith
  have hi : ‖suzukiExponentialWord xs (t/r)-1‖+
      ‖NormedSpace.exp ((t/r) • H)-1‖ ≤ 8*|t/(r : ℝ)| := by
    simpa [suzukiExponentialWord] using word_pair_increment_small xs [H] hx hy (t/r) hstep
  have hrem := actual_pauli_sixth_remainder (t/r) hstep
  have hc : (3/250 : ℝ) < ‖pauliFifthError‖ := actual_pauli_fifth_norm_lower
  have hh := centered_power_two_sided _ _ pauliFifthError (t/r) r hr hU hV hc hrem hi htotal
  rw [pf_segment_ideal_pow H t r hr] at hh
  have hscale : (r : ℝ)*‖pauliFifthError‖*|t/(r : ℝ)|^5 =
      ‖pauliFifthError‖*|t|^5/(r : ℝ)^4 := by
    rw [abs_div, abs_of_pos hrR, div_pow]
    field_simp
  rw [hscale] at hh
  exact hh

/-- Numerical lower bound for every positive repetition count. -/
theorem actual_pauli_segmented_lower (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/5000) :
    (9/1000 : ℝ)*|t|^5/(r : ℝ)^4 ≤
      ‖suzukiExponentialWord (recursiveSuzukiGenerators [iX,iZ] 1) (t/r)^r -
        NormedSpace.exp (t • (iX+iZ))‖ := by
  have hc : (3/250 : ℝ) < ‖pauliFifthError‖ := actual_pauli_fifth_norm_lower
  calc
    _ = (9/1000 : ℝ)*(|t|^5/(r : ℝ)^4) := by ring
    _ ≤ ((3/4 : ℝ)*‖pauliFifthError‖)*(|t|^5/(r : ℝ)^4) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (3/4 : ℝ)*(‖pauliFifthError‖*|t|^5/(r : ℝ)^4) := by ring
    _ ≤ _ := (actual_pauli_segmented_two_sided t r hr ht).1

/-- The lower bound consumes the actual repeated exponential list. -/
theorem actual_pauli_segmented_word_lower (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/5000) :
    (9/1000 : ℝ)*|t|^5/(r : ℝ)^4 ≤
      ‖(recursiveSuzukiWord [iX,iZ] 1 t r).prod -
        NormedSpace.exp (t • (iX+iZ))‖ := by
  simpa only [recursiveSuzukiWord, pf_segment_word_prod] using
    actual_pauli_segmented_lower t r hr ht

#check @actual_pauli_segmented_two_sided
#check @actual_pauli_segmented_word_lower
#print axioms actual_pauli_segmented_two_sided
#print axioms actual_pauli_segmented_lower
#print axioms actual_pauli_segmented_word_lower


-- A literal all-r consumer retains every exponential occurrence.
example (t : ℝ) (r : ℕ) (hr : 0 < r) (ht : |t| ≤ 1/5000) :
    (9/1000 : ℝ)*|t|^5/(r : ℝ)^4 ≤
      ‖(recursiveSuzukiWord
        [!![0, Complex.I; Complex.I, 0], !![Complex.I, 0; 0, -Complex.I]] 1 t r).prod -
        NormedSpace.exp (t •
          ((!![0, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
            !![Complex.I, 0; 0, -Complex.I]))‖ := by
  simpa only [iX, iZ] using actual_pauli_segmented_word_lower t r hr ht

/-- The numerical single-block lower bound at any real common strength. -/
theorem actual_pauli_scaled_word_lower (a t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |a*t| ≤ 1/5000) :
    (9/1000 : ℝ)*|a|^5*|t|^5/(r : ℝ)^4 ≤
      ‖(recursiveSuzukiWord [a • iX, a • iZ] 1 t r).prod -
        NormedSpace.exp (t • (a • iX+a • iZ))‖ := by
  have hw : recursiveSuzukiWord [a • iX, a • iZ] 1 t r =
      recursiveSuzukiWord [iX,iZ] 1 (a*t) r := by
    simpa only [List.map_cons, List.map_nil] using
      recursiveSuzukiWord_map_smul [iX,iZ] 1 a t r
  have hsum : t • (a • iX+a • iZ) = (a*t) • (iX+iZ) := by
    rw [← smul_add, smul_smul, mul_comm t a]
  rw [hw, hsum]
  simpa only [abs_mul, mul_pow, mul_assoc] using
    actual_pauli_segmented_word_lower (a*t) r hr ht

#print axioms recursiveSuzukiGenerators_map_smul
#print axioms recursiveSuzukiWord_map_smul
#print axioms actual_pauli_scaled_word_lower

/-- Common strength in the actual uncompressed repeated word, with both leading constants. -/
theorem actual_pauli_scaled_word_two_sided (a t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |a*t| ≤ 1/5000) :
    (3/4 : ℝ)*(‖pauliFifthError‖*|a|^5*|t|^5/(r : ℝ)^4) ≤
      ‖(recursiveSuzukiWord [a • iX, a • iZ] 1 t r).prod -
        NormedSpace.exp (t • (a • iX+a • iZ))‖ ∧
      ‖(recursiveSuzukiWord [a • iX, a • iZ] 1 t r).prod -
        NormedSpace.exp (t • (a • iX+a • iZ))‖ ≤
      (5/4 : ℝ)*(‖pauliFifthError‖*|a|^5*|t|^5/(r : ℝ)^4) := by
  have hw : recursiveSuzukiWord [a • iX, a • iZ] 1 t r =
      recursiveSuzukiWord [iX,iZ] 1 (a*t) r := by
    simpa only [List.map_cons, List.map_nil] using
      recursiveSuzukiWord_map_smul [iX,iZ] 1 a t r
  have hsum : t • (a • iX+a • iZ) = (a*t) • (iX+iZ) := by
    rw [← smul_add, smul_smul, mul_comm t a]
  rw [hw, hsum]
  simpa only [recursiveSuzukiWord, pf_segment_word_prod, abs_mul, mul_pow, mul_assoc] using
    actual_pauli_segmented_two_sided (a*t) r hr ht

#check @actual_pauli_scaled_word_two_sided
#check @actual_pauli_scaled_word_lower
#print axioms actual_pauli_scaled_word_two_sided

/-- Relative unitary of the actual uncompressed Pauli word. -/
noncomputable def pauliRelativeWord (t : ℝ) (r : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (NormedSpace.exp (t • (iX+iZ)))ᴴ * (recursiveSuzukiWord [iX,iZ] 1 t r).prod

private theorem pauli_execution_unitaries (t : ℝ) (r : ℕ) :
    NormedSpace.exp (t • (iX+iZ)) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    (recursiveSuzukiWord [iX,iZ] 1 t r).prod ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hX : iXᴴ = -iX := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> norm_num [iX, Matrix.conjTranspose_apply]
  have hZ : iZᴴ = -iZ := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> norm_num [iZ, Matrix.conjTranspose_apply]
  have hH : (iX+iZ)ᴴ = -(iX+iZ) := by
    rw [Matrix.conjTranspose_add, hX, hZ]
    abel
  have hxs : ∀ X ∈ recursiveSuzukiGenerators [iX,iZ] 1, Xᴴ = -X := by
    apply recursiveSuzukiGenerators_antiHermitian
    intro X hmem
    simp at hmem
    rcases hmem with rfl | rfl
    · exact hX
    · exact hZ
  refine ⟨general_trotter_exp_unitary _ t hH, ?_⟩
  have hp := (Matrix.unitaryGroup (Fin 2) ℂ).pow_mem
    (pf_word_unitary (recursiveSuzukiGenerators [iX,iZ] 1) (t/r) hxs) r
  simpa only [recursiveSuzukiWord, pf_segment_word_prod] using hp

theorem actual_pauli_relative_unitary (t : ℝ) (r : ℕ) :
    pauliRelativeWord t r ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  obtain ⟨hU, hW⟩ := pauli_execution_unitaries t r
  exact (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem (Unitary.star_mem hU) hW

theorem actual_pauli_relative_distance (t : ℝ) (r : ℕ) :
    ‖pauliRelativeWord t r - 1‖ =
      ‖(recursiveSuzukiWord [iX,iZ] 1 t r).prod -
        NormedSpace.exp (t • (iX+iZ))‖ := by
  have hU := (pauli_execution_unitaries t r).1
  have hh : (NormedSpace.exp (t • (iX+iZ)))ᴴ *
      NormedSpace.exp (t • (iX+iZ)) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hn := CStarRing.norm_mem_unitary_mul
    ((recursiveSuzukiWord [iX,iZ] 1 t r).prod - NormedSpace.exp (t • (iX+iZ)))
    (Unitary.star_mem hU)
  simpa only [Matrix.mul_sub, hh, Matrix.star_eq_conjTranspose, pauliRelativeWord] using hn

/-- Existing unitary diagonalization instantiated on the actual relative word. -/
theorem actual_pauli_relative_spectrum (t : ℝ) (r : ℕ) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ),
      Q * Qᴴ = 1 ∧ Qᴴ * Q = 1 ∧ (∀ j, ‖z j‖ = 1) ∧
      pauliRelativeWord t r = Q * Matrix.diagonal z * Qᴴ :=
  exists_unitary_phase_diagonalization _ (actual_pauli_relative_unitary t r)

theorem actual_pauli_relative_distance_lower (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/5000) :
    (9/1000 : ℝ)*|t|^5/(r : ℝ)^4 ≤ ‖pauliRelativeWord t r - 1‖ := by
  rw [actual_pauli_relative_distance]
  exact actual_pauli_segmented_word_lower t r hr ht

#check @actual_pauli_relative_spectrum
#check @actual_pauli_relative_distance_lower
#print axioms actual_pauli_relative_unitary
#print axioms actual_pauli_relative_distance
#print axioms actual_pauli_relative_spectrum
#print axioms actual_pauli_relative_distance_lower


/-! ## Actual determinant, paired phase and small-distance inputs (eighth round) -/

/-- A coarse actual-word distance bound sufficient to select the small phase. -/
theorem actual_pauli_relative_distance_upper (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/5000) :
    ‖pauliRelativeWord t r - 1‖ ≤ 8*|t| := by
  let xs := recursiveSuzukiGenerators [iX,iZ] 1
  let H := iX+iZ
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hstep : |t/(r : ℝ)| ≤ 1/5000 := by
    rw [abs_div, abs_of_pos hrR]
    exact (div_le_self (abs_nonneg _) hr1).trans ht
  obtain ⟨hV, hW⟩ := pauli_execution_unitaries (t/r) 1
  have hU : ‖suzukiExponentialWord xs (t/r)‖ ≤ 1 := by
    simpa [recursiveSuzukiWord, pf_segment_word_prod, suzukiExponentialWord, xs] using
      l2_norm_unitary_le_one hW
  have hVnorm : ‖NormedSpace.exp ((t/r) • H)‖ ≤ 1 :=
    l2_norm_unitary_le_one hV
  have hx : suzukiMass xs ≤ 14/3 := by
    dsimp [xs]
    rw [actual_pauli_mass]
    linarith [suzukiP_window_and_alpha.2.1]
  have hy : suzukiMass [H] ≤ 2 := by
    change ‖iX+iZ‖+0 ≤ 2
    have h := norm_add_le iX iZ
    rw [pauli_generator_norms.1, pauli_generator_norms.2] at h
    linarith
  have hi : ‖suzukiExponentialWord xs (t/r)-1‖+
      ‖NormedSpace.exp ((t/r) • H)-1‖ ≤ 8*|t/(r : ℝ)| := by
    simpa [suzukiExponentialWord] using
      word_pair_increment_small xs [H] hx hy (t/r) hstep
  have hd : ‖suzukiExponentialWord xs (t/r)-
      NormedSpace.exp ((t/r) • H)‖ ≤ 8*|t/(r : ℝ)| := by
    calc
      _ = ‖(suzukiExponentialWord xs (t/r)-1)-
          (NormedSpace.exp ((t/r) • H)-1)‖ := by congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans hi
  have hp := l2_norm_pow_sub_pow_le
    (suzukiExponentialWord xs (t/r)) (NormedSpace.exp ((t/r) • H)) hU hVnorm r
  rw [pf_segment_ideal_pow H t r hr] at hp
  rw [actual_pauli_relative_distance, recursiveSuzukiWord, pf_segment_word_prod]
  change ‖suzukiExponentialWord xs (t/r)^r - NormedSpace.exp (t • H)‖ ≤ 8*|t|
  calc
    _ ≤ (r : ℝ)*‖suzukiExponentialWord xs (t/r)-NormedSpace.exp ((t/r) • H)‖ := hp
    _ ≤ (r : ℝ)*(8*|t/(r : ℝ)|) :=
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
    _ = _ := by
      rw [abs_div, abs_of_pos hrR]
      field_simp

theorem actual_pauli_relative_distance_small (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/5000) :
    ‖pauliRelativeWord t r - 1‖ ≤ 1/625 := by
  exact (actual_pauli_relative_distance_upper t r hr ht).trans (by linarith)

/-- Unitary ideal evolution, exposed for the finite-tensor consumer. -/
theorem actual_pauli_ideal_unitary (t : ℝ) :
    NormedSpace.exp (t • (iX+iZ)) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (pauli_execution_unitaries t 0).1

#print axioms actual_pauli_ideal_unitary

#print axioms actual_pauli_relative_distance_upper
#print axioms actual_pauli_relative_distance_small

noncomputable def pauliFlip : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

theorem pauliFlip_sq : pauliFlip * pauliFlip = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliFlip, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

theorem pauliFlip_generators :
    pauliFlip * iX * pauliFlip = -iX ∧
    pauliFlip * iZ * pauliFlip = -iZ := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliFlip, iX, iZ, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

theorem pauli_scaled_exp_det (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : pauliFlip * A * pauliFlip = -A) (t : ℝ) :
    Matrix.det (NormedSpace.exp (t • A)) = 1 := by
  apply det_exp_eq_one_of_sign_conjugation pauliFlip (t • A) pauliFlip_sq
  simp only [Matrix.mul_smul, Matrix.smul_mul, hA, smul_neg]

#print axioms det_exp_eq_one_of_sign_conjugation
#print axioms pauliFlip_sq
#print axioms pauliFlip_generators
#print axioms recursiveSuzukiGenerators_sign_conjugation
#print axioms pauli_scaled_exp_det

#print axioms paired_unit_circle_values
#print axioms unitary_diagonal_det_product

theorem actual_pauli_word_det (k : ℕ) (t : ℝ) (r : ℕ) :
    Matrix.det ((recursiveSuzukiWord [iX, iZ] k t r).prod) = 1 := by
  have hb : ∀ X ∈ [iX, iZ], pauliFlip * X * pauliFlip = -X := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact pauliFlip_generators.1
    · exact pauliFlip_generators.2
  have hs := recursiveSuzukiGenerators_sign_conjugation pauliFlip [iX, iZ] k hb
  rw [recursiveSuzukiWord, pf_segment_word_prod, Matrix.det_pow,
    suzuki_word_det_of_sign_conjugation pauliFlip pauliFlip_sq _ hs, one_pow]

theorem actual_pauli_ideal_det (t : ℝ) :
    Matrix.det (NormedSpace.exp (t • (iX + iZ))) = 1 := by
  apply pauli_scaled_exp_det
  rw [Matrix.mul_add, Matrix.add_mul, pauliFlip_generators.1, pauliFlip_generators.2,
    neg_add]

theorem actual_pauli_relative_det (t : ℝ) (r : ℕ) :
    Matrix.det (pauliRelativeWord t r) = 1 := by
  rw [pauliRelativeWord, Matrix.det_mul, Matrix.det_conjTranspose,
    actual_pauli_ideal_det, actual_pauli_word_det]
  simp

theorem actual_pauli_paired_spectrum (t : ℝ) (r : ℕ) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (θ : ℝ),
      Q * Qᴴ = 1 ∧ Qᴴ * Q = 1 ∧
      pauliRelativeWord t r = Q * Matrix.diagonal z * Qᴴ ∧
      0 ≤ θ ∧ θ ≤ Real.pi ∧
      ((z 0 = Complex.exp (Complex.I * (θ : ℂ)) ∧
        z 1 = Complex.exp (Complex.I * (-(θ : ℂ)))) ∨
       (z 1 = Complex.exp (Complex.I * (θ : ℂ)) ∧
        z 0 = Complex.exp (Complex.I * (-(θ : ℂ))))) := by
  obtain ⟨Q, z, hQ, hQ', hn, hE⟩ := actual_pauli_relative_spectrum t r
  have hm := unitary_diagonal_det_product _ Q z hQ hE (actual_pauli_relative_det t r)
  obtain ⟨θ, h0, hπ, hp⟩ := paired_unit_circle_values z hn hm
  exact ⟨Q, z, θ, hQ, hQ', hE, h0, hπ, hp⟩

#print axioms suzuki_word_det_of_sign_conjugation
#print axioms actual_pauli_word_det
#print axioms actual_pauli_ideal_det
#print axioms actual_pauli_relative_det
#print axioms actual_pauli_paired_spectrum

theorem actual_pauli_paired_phase (t : ℝ) (r : ℕ) :
    ∃ (θ : ℝ) (vplus vminus : QState (Fin 2)),
      0 ≤ θ ∧ θ ≤ Real.pi ∧
      Normalized vplus ∧ Normalized vminus ∧
      pauliRelativeWord t r *ᵥ vplus = Complex.exp (Complex.I * θ) • vplus ∧
      pauliRelativeWord t r *ᵥ vminus = Complex.exp (Complex.I * (-θ)) • vminus ∧
      ‖pauliRelativeWord t r - 1‖ = 2 * Real.sin (θ/2) := by
  obtain ⟨Q, z, θ, hQ, hQ', hE, h0, hπ, hp⟩ := actual_pauli_paired_spectrum t r
  have hc := paired_diagonal_distance _ Q z θ hQ hE h0 hπ hp
  have hn := unitary_column_normalized Q hQ
  have he := diagonalization_column_eigen _ Q z hQ' hE
  rcases hp with ⟨hz0, hz1⟩ | ⟨hz1, hz0⟩
  · refine ⟨θ, (fun i => Q i 0), (fun i => Q i 1), h0, hπ, hn 0, hn 1, ?_, ?_, hc⟩
    · simpa only [hz0] using he 0
    · simpa only [hz1] using he 1
  · refine ⟨θ, (fun i => Q i 1), (fun i => Q i 0), h0, hπ, hn 1, hn 0, ?_, ?_, hc⟩
    · simpa only [hz1] using he 1
    · simpa only [hz0] using he 0

#print axioms unitary_diagonal_distance
#print axioms principal_phase_chord
#print axioms paired_diagonal_distance
#print axioms unitary_column_normalized
#print axioms diagonalization_column_eigen
#print axioms actual_pauli_paired_phase

end TrotterPauliResearch

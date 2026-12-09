import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeBase
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NearOppositePolynomialWord
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! The actual epsilon polynomial family and its original scalar stages. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki TrotterConnectedIsingResearch
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator

def polynomialA : Polynomial LocalMatrix :=
  Polynomial.C ((1/2 : ℝ) • axisX) + Polynomial.monomial 1 ((1/2 : ℝ) • axisY)

def polynomialB : Polynomial LocalMatrix :=
  Polynomial.C ((-1/2 : ℝ) • axisX) + Polynomial.monomial 1 ((1/2 : ℝ) • axisY)

theorem polynomial_input_sum : polynomialA+polynomialB=Polynomial.monomial 1 axisY := by
  have hX : (1/2 : ℝ) • axisX + (-1/2 : ℝ) • axisX=0 := by module
  have hY : (1/2 : ℝ) • axisY + (1/2 : ℝ) • axisY=axisY := by module
  calc
    _ = Polynomial.C ((1/2 : ℝ) • axisX + (-1/2 : ℝ) • axisX) +
        Polynomial.monomial 1 ((1/2 : ℝ) • axisY+(1/2 : ℝ) • axisY) := by
      rw [map_add,map_add]
      unfold polynomialA polynomialB
      abel
    _ = _ := by rw [hX,hY,map_zero,zero_add]

@[simp] theorem polynomialA_eval (ε : ℝ) : polynomialEval ε polynomialA=nearA ε := by
  rw [polynomialA,map_add,polynomialEval_C,polynomialEval_monomial,pow_one]
  rfl

@[simp] theorem polynomialB_eval (ε : ℝ) : polynomialEval ε polynomialB=nearB ε := by
  rw [polynomialB,map_add,polynomialEval_C,polynomialEval_monomial,pow_one]
  rfl

theorem polynomialA_mass : polynomialMass polynomialA ≤ 1 := by
  have hX : ‖axisX‖=(1 : ℝ) := TrotterPauliResearch.pauli_generator_norms.2
  have hY : ‖axisY‖=(1 : ℝ) := TrotterPauliResearch.pauli_generator_norms.1
  calc
    _ ≤ ‖(1/2 : ℝ) • axisX‖+‖(1/2 : ℝ) • axisY‖ := by
      simpa only [polynomialA,polynomialMass_C,polynomialMass_monomial] using!
        polynomialMass_add (Polynomial.C ((1/2 : ℝ) • axisX))
          (Polynomial.monomial 1 ((1/2 : ℝ) • axisY))
    _ = 1 := by rw [norm_smul,norm_smul,hX,hY]; norm_num

theorem polynomialB_mass : polynomialMass polynomialB ≤ 1 := by
  have hX : ‖axisX‖=(1 : ℝ) := TrotterPauliResearch.pauli_generator_norms.2
  have hY : ‖axisY‖=(1 : ℝ) := TrotterPauliResearch.pauli_generator_norms.1
  calc
    _ ≤ ‖(-1/2 : ℝ) • axisX‖+‖(1/2 : ℝ) • axisY‖ := by
      simpa only [polynomialB,polynomialMass_C,polynomialMass_monomial] using!
        polynomialMass_add (Polynomial.C ((-1/2 : ℝ) • axisX))
          (Polynomial.monomial 1 ((1/2 : ℝ) • axisY))
    _ = 1 := by rw [norm_smul,norm_smul,hX,hY]; norm_num

def polynomialSuzuki (hs : List (Polynomial LocalMatrix)) : ℕ → List (Polynomial LocalMatrix)
  | 0 => hs.map (fun p => (1/2 : ℝ) • p) ++ hs.reverse.map (fun p => (1/2 : ℝ) • p)
  | k+1 =>
    let xs := polynomialSuzuki hs k
    let a := recursiveSuzukiScale k
    let outer := xs.map (fun p => a • p)
    let middle := xs.map (fun p => (1-4*a) • p)
    outer ++ outer ++ middle ++ outer ++ outer

theorem polynomialSuzuki_eval (hs : List (Polynomial LocalMatrix)) (k : ℕ) (ε : ℝ) :
    (polynomialSuzuki hs k).map (polynomialEval ε) =
      recursiveSuzukiGenerators (hs.map (polynomialEval ε)) k := by
  induction k with
  | zero =>
    simp only [polynomialSuzuki,recursiveSuzukiGenerators,List.map_append,List.map_map,
      List.map_reverse,Function.comp_def,map_smul]
  | succ k ih =>
    simp only [polynomialSuzuki,recursiveSuzukiGenerators,List.map_append,List.map_map]
    have hscale (a : ℝ) :
        (polynomialSuzuki hs k).map (fun p => polynomialEval ε (a • p)) =
        (recursiveSuzukiGenerators (hs.map (polynomialEval ε)) k).map (fun X => a • X) := by
      rw [← ih,List.map_map]
      simp only [Function.comp_def,map_smul]
    simp only [Function.comp_def,hscale]

theorem recursiveScale_le_suzukiP (k : ℕ) : recursiveSuzukiScale k ≤ suzukiP := by
  have he : 1/(2*k+3 : ℝ) ≤ 1/3 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hc : (4 : ℝ)^(1/(2*k+3 : ℝ)) ≤ (4 : ℝ)^(1/3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  have hp : 0 < 4-(4 : ℝ)^(1/3 : ℝ) := by
    have h := suzukiP_order_conditions.1
    change 0 < (4-(4 : ℝ)^(1/3 : ℝ))⁻¹ at h
    exact inv_pos.mp h
  change (4-(4 : ℝ)^(1/(2*k+3 : ℝ)))⁻¹ ≤ (4-(4 : ℝ)^(1/3 : ℝ))⁻¹
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le hp (sub_le_sub_left hc 4)

theorem recursiveScale_lt_five_twelfths (k : ℕ) : recursiveSuzukiScale k < (5/12 : ℝ) :=
  (recursiveScale_le_suzukiP k).trans_lt TrotterPauliResearch.suzukiP_window_and_alpha.2.1

theorem polynomialSuzuki_listMass (hs : List (Polynomial LocalMatrix)) (k : ℕ) :
    polynomialListMass (polynomialSuzuki hs k) ≤ (7/3 : ℝ)^k * polynomialListMass hs := by
  induction k with
  | zero =>
    simp only [polynomialSuzuki,polynomialListMass_append,polynomialListMass_smul,
      polynomialListMass_reverse,pow_zero,one_mul]
    norm_num
    linarith
  | succ k ih =>
    have ha := (recursiveSuzukiScale_bounds k).1
    have hb : 1-4*recursiveSuzukiScale k < 0 := by linarith
    have hap : 0 < recursiveSuzukiScale k := by linarith
    have hhi := recursiveScale_lt_five_twelfths k
    have hm := polynomialListMass_nonneg (polynomialSuzuki hs k)
    simp only [polynomialSuzuki,polynomialListMass_append,polynomialListMass_smul,
      abs_of_pos hap,abs_of_neg hb]
    calc
      _ = (8*recursiveSuzukiScale k-1)*polynomialListMass (polynomialSuzuki hs k) := by ring
      _ ≤ (7/3 : ℝ)*polynomialListMass (polynomialSuzuki hs k) :=
        mul_le_mul_of_nonneg_right (by linarith) hm
      _ ≤ (7/3 : ℝ)*((7/3 : ℝ)^k * polynomialListMass hs) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

def coefficientMassBound (k : ℕ) : ℝ := 2*(7/3 : ℝ)^k

theorem coefficientMassBound_ge_two (k : ℕ) : 2 ≤ coefficientMassBound k := by
  have h : 1 ≤ (7/3 : ℝ)^k := one_le_pow₀ (by norm_num)
  unfold coefficientMassBound
  linarith

theorem polynomial_source_mass (k : ℕ) :
    polynomialListMass (polynomialSuzuki [polynomialA,polynomialB] k) ≤ coefficientMassBound k := by
  have hi : polynomialListMass [polynomialA,polynomialB] ≤ 2 := by
    simp only [polynomialListMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    linarith [polynomialA_mass,polynomialB_mass]
  exact (polynomialSuzuki_listMass _ k).trans
    (by unfold coefficientMassBound; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 7/3) k])

#print axioms polynomial_input_sum
#print axioms polynomialSuzuki_eval
#print axioms recursiveScale_lt_five_twelfths
#print axioms polynomial_source_mass
end TrotterNearOppositeResearch

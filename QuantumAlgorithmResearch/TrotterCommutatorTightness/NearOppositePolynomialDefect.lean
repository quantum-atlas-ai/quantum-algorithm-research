import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeDefect
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositePolynomialSource
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! Every normalized error coefficient is the evaluation of the actual
epsilon polynomial, with an exact vanishing constant term. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki TrotterConnectedIsingResearch
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator

def timeErrorCoefficient (k n : ℕ) (ε : ℝ) : LocalMatrix :=
  suzukiSeries (recursiveSuzukiGenerators [nearA ε,nearB ε] k) n -
    ((n.factorial : ℝ)⁻¹) • (ε • axisY)^n

def polynomialErrorCoefficient (k n : ℕ) : Polynomial LocalMatrix :=
  PowerSeries.coeff n (coefficientWord (polynomialSuzuki [polynomialA,polynomialB] k)) -
    ((n.factorial : ℝ)⁻¹) • (Polynomial.monomial 1 axisY)^n

def coefficientEnvelope (k n : ℕ) : ℝ := (coefficientMassBound k^n+1)/(n.factorial : ℝ)

theorem coefficientEnvelope_pos (k n : ℕ) : 0 < coefficientEnvelope k n := by
  have hm : 0 < coefficientMassBound k := lt_of_lt_of_le (by norm_num) (coefficientMassBound_ge_two k)
  unfold coefficientEnvelope
  positivity

theorem polynomialErrorCoefficient_eval (k n : ℕ) (ε : ℝ) :
    polynomialEval ε (polynomialErrorCoefficient k n)=timeErrorCoefficient k n ε := by
  unfold polynomialErrorCoefficient timeErrorCoefficient
  rw [map_sub,map_smul,map_pow,coefficientWord_matrix_map,polynomialSuzuki_eval,
    polynomialEval_monomial,pow_one]
  simp only [List.map_cons,List.map_nil,polynomialA_eval,polynomialB_eval]

theorem leading_timeError_eq (k : ℕ) (ε : ℝ) :
    timeErrorCoefficient k (2*k+3) ε=normalizedDefect k ε := by
  simp only [timeErrorCoefficient,normalizedDefect,near_sum]

theorem polynomialErrorCoefficient_mass (k n : ℕ) :
    polynomialMass (polynomialErrorCoefficient k n) ≤ coefficientEnvelope k n := by
  have hm := polynomialListMass_nonneg (polynomialSuzuki [polynomialA,polynomialB] k)
  have hword : polynomialMass (PowerSeries.coeff n
      (coefficientWord (polynomialSuzuki [polynomialA,polynomialB] k))) ≤
        coefficientMassBound k^n/(n.factorial : ℝ) := by
    apply (polynomialWord_coefficient_mass _ n).trans
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hm (polynomial_source_mass k) n) (by positivity)
  have hy : polynomialMass (Polynomial.monomial 1 axisY)=1 := by
    rw [polynomialMass_monomial]
    exact TrotterPauliResearch.pauli_generator_norms.1
  have hideal : polynomialMass (((n.factorial : ℝ)⁻¹) •
      (Polynomial.monomial 1 axisY)^n) ≤ 1/(n.factorial : ℝ) := by
    rw [polynomialMass_smul,abs_of_nonneg (by positivity)]
    have hpow := polynomialMass_pow (Polynomial.monomial 1 axisY) n
    rw [hy,one_pow] at hpow
    simpa only [one_div,mul_one] using! mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ (n.factorial : ℝ)⁻¹ by positivity)
  unfold polynomialErrorCoefficient coefficientEnvelope
  calc
    _ ≤ _ := polynomialMass_sub _ _
    _ ≤ coefficientMassBound k^n/(n.factorial : ℝ)+1/(n.factorial : ℝ) :=
      add_le_add hword hideal
    _ = _ := by ring

theorem actual_coefficient_zero_epsilon (k n : ℕ) :
    suzukiSeries (recursiveSuzukiGenerators [nearA 0,nearB 0] k) n =
      if n=0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) (nearDualWord_fst k)
  rw [coeff_fstSeries,nearDualWord,tangent_coefficient_fst] at h
  have he : (tangentSuzuki [tangentA,tangentB] k).map TrivSqZeroExt.fst =
      recursiveSuzukiGenerators [nearA 0,nearB 0] k := by
    simpa only [tangentEval_zero,List.map_cons,List.map_nil,nearA,nearB] using!
      tangentSuzuki_eval [tangentA,tangentB] k 0
  simpa only [he,PowerSeries.coeff_one] using! h

theorem polynomialErrorCoefficient_constant (k n : ℕ) :
    (polynomialErrorCoefficient k n).coeff 0=0 := by
  rw [← polynomialEval_zero,polynomialErrorCoefficient_eval,timeErrorCoefficient,
    actual_coefficient_zero_epsilon]
  cases n <;> simp

theorem polynomialErrorCoefficient_linear (k : ℕ) :
    (polynomialErrorCoefficient k (2*k+3)).coeff 1 = (-leadingConstant k) • axisY := by
  have h := polynomialEval_hasDerivAt (polynomialErrorCoefficient k (2*k+3))
  have he : (fun ε : ℝ => polynomialEval ε (polynomialErrorCoefficient k (2*k+3))) =
      normalizedDefect k := by
    funext ε
    rw [polynomialErrorCoefficient_eval,leading_timeError_eq]
  rw [he] at h
  exact h.unique (normalizedDefect_hasDerivAt k)

theorem timeErrorCoefficient_epsilon_bound (k n : ℕ) (ε : ℝ) (hε : |ε| ≤ 1) :
    ‖timeErrorCoefficient k n ε‖ ≤ |ε| * coefficientEnvelope k n := by
  rw [← polynomialErrorCoefficient_eval]
  have hz : ∀ j < 1,(polynomialErrorCoefficient k n).coeff j=0 := by
    intro j hj
    have he : j=0 := by omega
    subst j
    exact polynomialErrorCoefficient_constant k n
  calc
    _ ≤ |ε|^1 * polynomialMass (polynomialErrorCoefficient k n) :=
      polynomialEval_order_bound _ 1 ε hε hz
    _ ≤ _ := by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_left (polynomialErrorCoefficient_mass k n) (abs_nonneg ε)

theorem normalizedDefect_linear_remainder (k : ℕ) (ε : ℝ) (hε : |ε| ≤ 1) :
    ‖normalizedDefect k ε-ε • ((-leadingConstant k) • axisY)‖ ≤
      ε^2 * coefficientEnvelope k (2*k+3) := by
  rw [← leading_timeError_eq,← polynomialErrorCoefficient_eval,
    ← polynomialErrorCoefficient_linear]
  exact (polynomialEval_linear_remainder _ ε hε (polynomialErrorCoefficient_constant k _)).trans
    (mul_le_mul_of_nonneg_left (polynomialErrorCoefficient_mass k _) (sq_nonneg ε))

#print axioms polynomialErrorCoefficient_eval
#print axioms polynomialErrorCoefficient_mass
#print axioms polynomialErrorCoefficient_constant
#print axioms polynomialErrorCoefficient_linear
#print axioms timeErrorCoefficient_epsilon_bound
#print axioms normalizedDefect_linear_remainder
end TrotterNearOppositeResearch

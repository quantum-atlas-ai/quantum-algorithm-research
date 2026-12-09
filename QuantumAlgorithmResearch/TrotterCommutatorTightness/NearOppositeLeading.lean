import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeRecursive
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! Nonzero first variation at the first unmatched degree, at every level. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki TrotterConnectedIsingResearch
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem axisX_mul_conjugator : axisX*conjugator=(-1/2 : ℝ) • axisY := by
  rw [conjugator,mul_smul_comm,← mul_assoc,← pow_two,axisX_sq,neg_one_mul]
  module

theorem axisX_odd_conjugator (j : ℕ) :
    axisX^(2*j+1)*conjugator=((-1 : ℝ)^j * (-1/2)) • axisY := by
  rw [pow_add,pow_mul,axisX_sq,← neg_one_smul ℝ (1 : LocalMatrix),
    smul_pow,one_pow,pow_one,smul_mul_assoc,one_mul,smul_mul_assoc,
    axisX_mul_conjugator,smul_smul]

theorem near_base_coefficient (n : ℕ) :
    (PowerSeries.coeff n (nearDualWord 0)).snd =
      (2 : ℝ) •
        ((((-1/2 : ℝ)^n / (n.factorial : ℝ)) • axisX^n -
          (((1/2 : ℝ)^n / (n.factorial : ℝ)) • axisX^n)) * conjugator) := by
  have h := congrArg (fun z : TrivSqZeroExt (PowerSeries LocalMatrix) (PowerSeries LocalMatrix) =>
    PowerSeries.coeff n z.snd) (near_strang_split 1)
  rw [← nearDualWord_base] at h
  simpa only [splitSeries_snd,coeff_sndSeries,TrivSqZeroExt.snd_mk,
    PowerSeries.coeff_smul,PowerSeries.coeff_mul_C,map_sub,coefficientExp_coeff,
    neg_div,one_div] using h

theorem near_base_odd_coefficient (j : ℕ) :
    (PowerSeries.coeff (2*j+1) (nearDualWord 0)).snd =
      ((-1 : ℝ)^j / (4^j * ((2*j+1).factorial : ℝ))) • axisY := by
  have ho : Odd (2*j+1) := ⟨j,rfl⟩
  have hn : (-1/2 : ℝ)^(2*j+1) = -(1/2 : ℝ)^(2*j+1) := by
    rw [neg_div,ho.neg_pow]
  have htwo : (2 : ℝ)^(2*j+1)=2*4^j := by
    rw [pow_add,pow_mul,pow_one]
    norm_num
    ring
  rw [near_base_coefficient,hn]
  simp only [sub_mul,smul_mul_assoc,axisX_odd_conjugator,smul_smul,← sub_smul]
  congr 1
  rw [div_pow,one_pow,htwo]
  field_simp
  ring

theorem near_leading_coefficient (k : ℕ) :
    (PowerSeries.coeff (2*k+3) (nearDualWord k)).snd =
      (-leadingConstant k) • axisY := by
  have hn : 2*k+3=2*(k+1)+1 := by omega
  rw [nearDualWord_coefficient_product,hn,near_base_odd_coefficient,smul_smul]
  congr 1
  unfold leadingConstant
  rw [← hn,Finset.prod_neg,Finset.card_range,pow_succ]
  ring

/-- The first epsilon derivative belongs to the actual frozen recursive
matrix coefficient, rather than an independently defined recurrence. -/
theorem actual_leading_coefficient_hasDerivAt (k : ℕ) :
    HasDerivAt (fun ε => suzukiSeries
      (recursiveSuzukiGenerators [nearA ε,nearB ε] k) (2*k+3))
      ((-leadingConstant k) • axisY) 0 := by
  simpa only [near_leading_coefficient] using near_actual_coefficient_hasDerivAt k (2*k+3)

theorem leading_derivative_norm (k : ℕ) :
    ‖(-leadingConstant k) • axisY‖=leadingConstant k := by
  rw [norm_smul]
  have hy : ‖axisY‖=(1 : ℝ) := TrotterPauliResearch.pauli_generator_norms.1
  rw [hy,mul_one,Real.norm_eq_abs,abs_neg,abs_of_pos (leadingConstant_pos k)]

#print axioms near_base_odd_coefficient
#print axioms near_leading_coefficient
#print axioms actual_leading_coefficient_hasDerivAt
#print axioms leading_derivative_norm
end TrotterNearOppositeResearch

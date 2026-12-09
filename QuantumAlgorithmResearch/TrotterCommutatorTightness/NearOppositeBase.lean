import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeSeries
import QuantumAlgorithmResearch.TrotterCommutatorTightness.PauliFourthOrderCoefficient
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Foundations.OperatorErrors.OperatorError
/-! The actual four-position near-opposite Strang word in first variation. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix TrotterConnectedIsingResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

def axisX : LocalMatrix := TrotterPauliResearch.iZ
def axisY : LocalMatrix := TrotterPauliResearch.iX
def conjugator : LocalMatrix := (1/2 : ℝ) • (axisX*axisY)
def tangentA : Tangent := ((1/2 : ℝ) • axisX, (1/2 : ℝ) • axisY)
def tangentB : Tangent := ((-1/2 : ℝ) • axisX, (1/2 : ℝ) • axisY)
def nearA (ε : ℝ) : LocalMatrix := tangentEval tangentA ε
def nearB (ε : ℝ) : LocalMatrix := tangentEval tangentB ε

theorem nearA_eq (ε : ℝ) : nearA ε = (1/2 : ℝ) • (axisX + ε • axisY) := by
  simp [nearA, tangentEval, tangentA, smul_add, smul_smul, mul_comm]

theorem nearB_eq (ε : ℝ) : nearB ε = (1/2 : ℝ) • (-axisX + ε • axisY) := by
  simp [nearB, tangentEval, tangentB, smul_add, smul_smul, mul_comm]
  module

theorem axisX_sq : axisX^2 = -1 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    norm_num [axisX, TrotterPauliResearch.iZ, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem conjugator_cross : axisX*conjugator = conjugator*(-axisX) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    norm_num [axisX, axisY, conjugator, TrotterPauliResearch.iZ,
      TrotterPauliResearch.iX, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

theorem tangentA_conjugate :
    tangentA = (tangentPair 1 conjugator * TrivSqZeroExt.inl ((1/2 : ℝ) • axisX) *
      tangentPair 1 (-conjugator)) := by
  apply TrivSqZeroExt.ext <;> ext i j : 2
  all_goals fin_cases i <;> fin_cases j <;>
    norm_num [tangentA, tangent_snd_mul, axisX, axisY, conjugator,
      TrotterPauliResearch.iZ, TrotterPauliResearch.iX, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

theorem tangentB_conjugate :
    tangentB = (tangentPair 1 (-conjugator) * TrivSqZeroExt.inl ((-1/2 : ℝ) • axisX) *
      tangentPair 1 conjugator) := by
  apply TrivSqZeroExt.ext <;> ext i j : 2
  all_goals fin_cases i <;> fin_cases j <;>
    norm_num [tangentB, tangent_snd_mul, axisX, axisY, conjugator,
      TrotterPauliResearch.iZ, TrotterPauliResearch.iX, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

theorem split_exp_A (a : ℝ) :
    splitSeries (coefficientExp tangentA a) =
      (coefficientExp axisX (a/2),
        PowerSeries.C conjugator * coefficientExp axisX (a/2) -
          coefficientExp axisX (a/2) * PowerSeries.C conjugator) := by
  rw [tangentA_conjugate, splitSeries_exp_conjugate, coefficientExp_smul,
    show a*(1/2 : ℝ)=a/2 by ring]

theorem split_exp_B (a : ℝ) :
    splitSeries (coefficientExp tangentB a) =
      (coefficientExp axisX (-a/2),
        -(PowerSeries.C conjugator * coefficientExp axisX (-a/2)) +
          coefficientExp axisX (-a/2) * PowerSeries.C conjugator) := by
  rw [tangentB_conjugate]
  have h := splitSeries_exp_conjugate ((-1/2 : ℝ) • axisX) (-conjugator) a
  rw [neg_neg, coefficientExp_smul, show a*(-1/2 : ℝ) = -a/2 by ring] at h
  simpa only [map_neg, neg_mul, mul_neg, sub_neg_eq_add] using h

theorem near_strang_split (a : ℝ) :
    splitSeries (strangCoefficientSeries tangentA tangentB a) =
      (1, (2 : ℝ) • ((coefficientExp axisX (-a/2) - coefficientExp axisX (a/2)) *
        PowerSeries.C conjugator)) := by
  have he : (a/2)/2=a/4 := by ring
  rw [strangCoefficientSeries, map_mul, map_mul, split_exp_A, split_exp_B, he]
  let E := coefficientExp axisX (a/4)
  let F := coefficientExp axisX (-a/2)
  let C := PowerSeries.C conjugator
  have hunit : E*F*E=1 := by
    dsimp [E,F]
    rw [coefficientExp_add, coefficientExp_add,
      show a/4 + -a/2 + a/4 = 0 by ring, coefficientExp_zero_time]
  have hcross (b : ℝ) : C*coefficientExp axisX b=coefficientExp axisX (-b)*C := by
    simpa only [neg_neg] using (coefficientExp_cross axisX conjugator conjugator_cross (-b)).symm
  have hleft : E*F*C*E=coefficientExp axisX (-a/2)*C := by
    change coefficientExp axisX (a/4) * coefficientExp axisX (-a/2) * C *
      coefficientExp axisX (a/4) = _
    rw [mul_assoc (coefficientExp axisX (a/4) * coefficientExp axisX (-a/2)), hcross,
      ← mul_assoc, coefficientExp_add, coefficientExp_add,
      show a/4 + -a/2 + -(a/4) = -a/2 by ring]
  have hright : E*C*F*E=coefficientExp axisX (a/2)*C := by
    change coefficientExp axisX (a/4) * C * coefficientExp axisX (-a/2) *
      coefficientExp axisX (a/4) = _
    rw [mul_assoc (coefficientExp axisX (a/4) * C), coefficientExp_add,
      mul_assoc, hcross, ← mul_assoc, coefficientExp_add,
      show a/4 + -(-a/2+a/4)=a/2 by ring]
  apply TrivSqZeroExt.ext
  · change E*F*E=1
    exact hunit
  · simp only [TrivSqZeroExt.snd_mul,TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk,
      smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
    change E*F*(C*E-E*C) + (E * (-(C*F)+F*C) + (C*E-E*C)*F)*E = _
    calc
      _ = C*(E*F*E) - (E*F*E)*C + (2 : ℝ) • (E*F*C*E-E*C*F*E) := by
        rw [two_smul]
        noncomm_ring
      _ = (2 : ℝ) • ((coefficientExp axisX (-a/2)-coefficientExp axisX (a/2))*C) := by
        rw [hunit,hleft,hright]
        simp only [mul_one, one_mul, sub_self, zero_add, sub_mul]

#print axioms tangentA_conjugate
#print axioms tangentB_conjugate
#print axioms near_strang_split
end TrotterNearOppositeResearch

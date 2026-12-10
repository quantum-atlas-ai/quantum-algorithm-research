import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticZeroCouplingLeading
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLeadingCoefficient
import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorSource.TensorPhaseLowerBound
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterNearOppositeResearch (axisY normalizedDefect perturbationWindow
  perturbationWindow_le_one leadingConstant leadingConstant_pos coefficientEnvelope
  coefficientEnvelope_pos normalizedDefect_linear_remainder)
open Qatlib.Concepts.TensorRegisters.RegisterModel
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem originalLeading_zero_coupling_slots (N k : ℕ) (ε : ℝ) :
    originalLeading N k ε 0 = ∑ j : Fin N, slot j (normalizedDefect k ε) := by
  simpa only [originalLeading, leadingCoefficient,
    show 2*(k+1)+1=2*k+3 by omega] using zero_coupling_leading_slot_sum N k ε

private theorem axisY_ones : axisY *ᵥ (fun _ : Fin 2 => (1 : ℂ)) =
    Complex.I • (fun _ : Fin 2 => (1 : ℂ)) := by
  funext i
  fin_cases i <;>
    norm_num [axisY, TrotterPauliResearch.iX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem slot_axisY_ones {N : ℕ} (j : Fin N) :
    slot j axisY *ᵥ (fun _ : Fin N → Fin 2 => (1 : ℂ)) =
      Complex.I • (fun _ : Fin N → Fin 2 => (1 : ℂ)) := by
  have h := Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound.productMatrix_mulVec_eigen
    (fun i : Fin N => if i=j then axisY else 1)
    (fun _ : Fin N => fun _ : Fin 2 => (1 : ℂ))
    (fun i : Fin N => if i=j then Complex.I else 1) (by
      intro i
      by_cases hi : i=j
      · simpa only [if_pos hi] using axisY_ones
      · simp only [if_neg hi, Matrix.one_mulVec, one_smul])
  have hone : PiTensorState (fun _ : Fin N => fun _ : Fin 2 => (1 : ℂ)) =
      (fun _ : Fin N → Fin 2 => (1 : ℂ)) := by
    funext x
    change (∏ _i : Fin N, (1 : ℂ)) = 1
    exact Finset.prod_const_one
  have hprod : (∏ i : Fin N, if i=j then Complex.I else 1) = Complex.I := by simp
  rw [hone, hprod] at h
  exact h

/-- The lower bound is witnessed by the nonzero all-ones product vector.
Single-slot isometry alone would not prove additivity of this norm. -/
theorem sum_axisY_norm (N : ℕ) : ‖∑ j : Fin N, slot j axisY‖ = (N : ℝ) := by
  apply le_antisymm
  · calc
      _ ≤ ∑ j : Fin N, ‖slot j axisY‖ := norm_sum_le _ _
      _ = _ := by
        simp only [TrotterOrderedBlockResearch.slot_norm,
          show ‖axisY‖ = (1 : ℝ) from TrotterPauliResearch.pauli_generator_norms.1,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · let v : QState (Fin N → Fin 2) := fun _ => 1
    have hv : 0 < ‖toEuclidean_fromVec v‖ := by
      apply norm_pos_iff.mpr
      intro hz
      have he := congrArg (fun x : EuclideanSpace ℂ (Fin N → Fin 2) =>
        WithLp.ofLp x (fun _ => 0)) hz
      change (1 : ℂ) = 0 at he
      exact one_ne_zero he
    have he : (∑ j : Fin N, slot j axisY) *ᵥ v = ((N : ℂ)*Complex.I) • v := by
      simp only [Matrix.sum_mulVec, v, slot_axisY_ones, ← Finset.sum_smul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hb := l2_norm_mulVec_fromVec_le (∑ j : Fin N, slot j axisY) v
    rw [he] at hb
    change ‖((N : ℂ)*Complex.I) • toEuclidean_fromVec v‖ ≤
      ‖∑ j : Fin N, slot j axisY‖*‖toEuclidean_fromVec v‖ at hb
    rw [norm_smul, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one] at hb
    exact (mul_le_mul_iff_left₀ hv).mp (by simpa only [mul_comm] using hb)

private theorem slot_sub {N : ℕ} (j : Fin N) (A B : LocalMatrix) :
    slot j (A-B) = slot j A-slot j B := map_sub (slotHom j) A B

theorem originalLeading_zero_coupling_remainder (N k : ℕ) (ε : ℝ)
    (hε : |ε| ≤ 1) :
    ‖originalLeading N k ε 0-
      (ε*(-leadingConstant k)) • (∑ j : Fin N, slot j axisY)‖ ≤
      (N : ℝ)*ε^2*coefficientEnvelope k (2*k+3) := by
  have he : originalLeading N k ε 0-
      (ε*(-leadingConstant k)) • (∑ j : Fin N, slot j axisY) =
      ∑ j : Fin N, slot j
        (normalizedDefect k ε-ε • ((-leadingConstant k) • axisY)) := by
    rw [originalLeading_zero_coupling_slots]
    simp only [slot_sub, slot_smul, smul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
  rw [he]
  calc
    _ ≤ ∑ j : Fin N, ‖slot j
        (normalizedDefect k ε-ε • ((-leadingConstant k) • axisY))‖ := norm_sum_le _ _
    _ = (N : ℝ)*‖normalizedDefect k ε-ε • ((-leadingConstant k) • axisY)‖ := by
      simp only [TrotterOrderedBlockResearch.slot_norm, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (N : ℝ)*(ε^2*coefficientEnvelope k (2*k+3)) :=
      mul_le_mul_of_nonneg_left (normalizedDefect_linear_remainder k ε hε) (Nat.cast_nonneg N)
    _ = _ := by ring

theorem originalLeading_zero_coupling_lower (N k : ℕ) (ε : ℝ)
    (hε : |ε| ≤ perturbationWindow k) :
    (N : ℝ)*|ε| *leadingConstant k/2 ≤ ‖originalLeading N k ε 0‖ := by
  have hunit : |ε| ≤ 1 := hε.trans (perturbationWindow_le_one k)
  have hratio : |ε| ≤ leadingConstant k/(2*coefficientEnvelope k (2*k+3)) :=
    hε.trans (min_le_right _ _)
  have hmul : |ε| *(2*coefficientEnvelope k (2*k+3)) ≤ leadingConstant k :=
    (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2)
      (coefficientEnvelope_pos k (2*k+3)))).mp hratio
  have hlin : |ε| *coefficientEnvelope k (2*k+3) ≤ leadingConstant k/2 := by
    linarith
  have hsmall : ε^2*coefficientEnvelope k (2*k+3) ≤ |ε| *leadingConstant k/2 := by
    calc
      _ = |ε| *(|ε| *coefficientEnvelope k (2*k+3)) := by rw [← sq_abs]; ring
      _ ≤ |ε| *(leadingConstant k/2) := mul_le_mul_of_nonneg_left hlin (abs_nonneg ε)
      _ = _ := by ring
  have hrem := originalLeading_zero_coupling_remainder N k ε hunit
  have hrem' : ‖originalLeading N k ε 0-
      (ε*(-leadingConstant k)) • (∑ j : Fin N, slot j axisY)‖ ≤
      (N : ℝ)*|ε| *leadingConstant k/2 := by
    calc
      _ ≤ (N : ℝ)*ε^2*coefficientEnvelope k (2*k+3) := hrem
      _ = (N : ℝ)*(ε^2*coefficientEnvelope k (2*k+3)) := by ring
      _ ≤ (N : ℝ)*(|ε| *leadingConstant k/2) :=
        mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg N)
      _ = _ := by ring
  have hnorm : ‖(ε*(-leadingConstant k)) • (∑ j : Fin N, slot j axisY)‖ =
      (N : ℝ)*|ε| *leadingConstant k := by
    rw [norm_smul, sum_axisY_norm, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (leadingConstant_pos k)]
    ring
  have hn := norm_sub_le (originalLeading N k ε 0)
    (originalLeading N k ε 0-(ε*(-leadingConstant k)) • (∑ j : Fin N, slot j axisY))
  have he : originalLeading N k ε 0-
      (originalLeading N k ε 0-(ε*(-leadingConstant k)) • (∑ j : Fin N, slot j axisY)) =
      (ε*(-leadingConstant k)) • (∑ j : Fin N, slot j axisY) := by abel
  rw [he, hnorm] at hn
  linarith

#print axioms originalLeading_zero_coupling_slots
#print axioms sum_axisY_norm
#print axioms originalLeading_zero_coupling_remainder
#print axioms originalLeading_zero_coupling_lower
end TrotterNonquadraticResearch

import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers
import Qatlib.Concepts.TrotterFormula.GeneralOrder.GeneralTrotterOrder
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingCanonicalLog
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingActualTransport
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! Continuity and uniform near-identity bounds for the actual lift path. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Qatlib
open scoped BigOperators Matrix.Norms.L2Operator

def rhoLinear (n : ℕ) : SingleParticle n →ₗ[ℝ] Register n where
  toFun := rho
  map_add' := rho_add
  map_smul' := rho_smul

theorem continuous_rho (n : ℕ) : Continuous (rho : SingleParticle n → Register n) :=
  (rhoLinear n).continuous_of_finiteDimensional

theorem continuous_real_matrix_exp (n : ℕ) :
    Continuous (NormedSpace.exp : SingleParticle n → SingleParticle n) := by
  apply continuous_iff_continuousAt.mpr
  intro K
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) K).continuousAt

theorem continuous_spin_matrix_exp (n : ℕ) :
    Continuous (NormedSpace.exp : Register n → Register n) := by
  apply continuous_iff_continuousAt.mpr
  intro K
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) K).continuousAt

theorem continuous_realExpProduct {n : ℕ} (xs : List (SingleParticle n)) :
    Continuous (realExpProduct xs) := by
  induction xs with
  | nil => simpa only [realExpProduct,List.map_nil,List.prod_nil] using!
      (continuous_const : Continuous (fun _ : ℝ => (1 : SingleParticle n)))
  | cons K xs ih =>
    have he : Continuous (fun t : ℝ => NormedSpace.exp (t • K)) :=
      (continuous_real_matrix_exp n).comp (continuous_id.smul continuous_const)
    simpa only [realExpProduct,List.map_cons,List.prod_cons] using! he.mul ih

theorem continuous_original_relative_real (n : ℕ) :
    Continuous (fun t : ℝ => relativeRealWord n 1 t 1) := by
  have he := (continuous_real_matrix_exp n).comp
    (continuous_id.neg.smul (continuous_const : Continuous (fun _ : ℝ => fieldMatrix n+bondMatrix n)))
  have hw := continuous_realExpProduct (realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1)
  simpa only [relativeRealWord_eq_grouped,groupedRelativeRealProduct,Nat.cast_one,div_one,pow_one,
    Function.comp_def,Pi.mul_apply,id_eq] using! he.mul hw

theorem continuous_original_relative_spin (n : ℕ) :
    Continuous (fun t : ℝ => relativeSpinWord n 1 t 1) := by
  have he := (trotter_exp_contDiff (isingGenerators n).sum).continuous.comp continuous_id.neg
  have hw := (general_trotter_word_contDiff (recursiveSuzukiGenerators (isingGenerators n) 1)).continuous
  simpa only [relativeSpinWord,ising_ideal_adjoint,recursiveSuzukiWord,List.replicate_one,
    List.flatten_cons,List.flatten_nil,List.append_nil,Nat.cast_one,div_one,suzukiExponentialWord,
    Function.comp_def,Pi.mul_apply,id_eq] using! he.mul hw

theorem original_relative_real_zero (n : ℕ) : relativeRealWord n 1 0 1=1 := by
  simp [relativeRealWord,singleParticleSuzukiWord]

theorem original_relative_spin_zero (n : ℕ) : relativeSpinWord n 1 0 1=1 := by
  simp [relativeSpinWord,recursiveSuzukiWord]

theorem original_relative_real_near_one (n : ℕ) (t : ℝ) (ht : |t| ≤ 1/60000) :
    ‖relativeRealWord n 1 t 1-1‖ ≤ 5*|t|^5 := by
  have he : ‖relativeRealWord n 1 t 1-1-t^5 • isingFifthCoefficient n‖ ≤ 1420*|t|^6 := by
    simpa using! actual_ising_all_r_transport n t 1 (by norm_num) ht
  have hn : ‖t^5 • isingFifthCoefficient n‖ ≤ (9/2 : ℝ)*|t|^5 := by
    rw [norm_smul,Real.norm_eq_abs,abs_pow]
    exact (mul_le_mul_of_nonneg_left (isingFifthCoefficient_norm_le_nine_halves n)
      (pow_nonneg (abs_nonneg t) _)).trans_eq (by ring)
  have hsum := norm_add_le (relativeRealWord n 1 t 1-1-t^5 • isingFifthCoefficient n)
    (t^5 • isingFifthCoefficient n)
  have hrew : (relativeRealWord n 1 t 1-1-t^5 • isingFifthCoefficient n)+
      t^5 • isingFifthCoefficient n=relativeRealWord n 1 t 1-1 := by abel
  rw [hrew] at hsum
  have hcoef : 1420*|t|+(9/2 : ℝ) ≤ 5 := by linarith
  have hp := mul_le_mul_of_nonneg_right hcoef (pow_nonneg (abs_nonneg t) 5)
  nlinarith only [hsum,he,hn,hp]

theorem original_relative_real_small (n : ℕ) (t : ℝ) (ht : |t| ≤ 1/60000) :
    ‖relativeRealWord n 1 t 1-1‖ ≤ 1/2 := by
  have he := original_relative_real_near_one n t ht
  have hp : |t|^5 ≤ (1/60000 : ℝ)^5 := by gcongr
  norm_num at hp
  linarith

#print axioms continuous_rho
#print axioms continuous_real_matrix_exp
#print axioms continuous_spin_matrix_exp
#print axioms continuous_realExpProduct
#print axioms continuous_original_relative_real
#print axioms continuous_original_relative_spin
#print axioms original_relative_real_zero
#print axioms original_relative_spin_zero
#print axioms original_relative_real_near_one
#print axioms original_relative_real_small
end TrotterConnectedIsingResearch

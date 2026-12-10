import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingPositiveLift
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingSpinExpBound
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingUniformLower
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch Qatlib.Foundations.OperatorErrors.OperatorError
/-! The upper half and two-sided bound for the same original full-register word. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Qatlib
open scoped BigOperators Matrix.Norms.L2Operator

theorem original_ising_single_step_upper (n : ℕ) (t : ℝ) (ht : |t| ≤ 1/60000) :
    ‖(recursiveSuzukiWord (isingGenerators n) 1 t 1).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ 6*(n : ℝ)*|t|^5 := by
  rw [←ising_relative_error_norm,ising_relative_positive_canonical_lift n t ht]
  let E := relativeRealWord n 1 t 1
  let K := canonicalRealLog E
  have hE : Eᵀ*E=1 := (ising_relative_specialOrthogonal n 1 t 1).1
  have hsmall : ‖E-1‖ ≤ 1/2 := original_relative_real_small n t ht
  have hK : IsSkew K := canonicalRealLog_skew E hE hsmall
  have hnorm := canonicalRealLog_norm E hE hsmall
  have hnear := original_relative_real_near_one n t ht
  calc
    _ ≤ (n : ℝ)/2*‖K‖ := norm_exp_rho_sub_one_le_sites K hK
    _ ≤ (n : ℝ)/2*((3/2 : ℝ)*‖E-1‖) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ (n : ℝ)/2*((3/2 : ℝ)*(5*|t|^5)) := by gcongr
    _ = (15/4 : ℝ)*((n : ℝ)*|t|^5) := by ring
    _ ≤ 6*((n : ℝ)*|t|^5) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (Nat.cast_nonneg n) (by positivity))
    _ = _ := by ring

theorem original_ising_segmented_upper (n : ℕ) (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ 6*(n : ℝ)*|t|^5/(r : ℝ)^4 := by
  let hs := isingGenerators n
  let xs := recursiveSuzukiGenerators hs 1
  let h := t/(r : ℝ)
  let W := suzukiExponentialWord xs h
  let U := NormedSpace.exp (h • hs.sum)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hstep : |h| ≤ 1/60000 := by
    dsimp [h]
    rw [abs_div,abs_of_pos hrR]
    exact (div_le_self (abs_nonneg t) hr1).trans ht
  have hw : (recursiveSuzukiWord hs 1 h 1).prod=W := by
    simp [recursiveSuzukiWord,W,suzukiExponentialWord,xs]
  have hfull : (recursiveSuzukiWord hs 1 t r).prod=W^r := by
    simp [recursiveSuzukiWord,List.prod_flatten,W,suzukiExponentialWord,xs,h]
  have hW : ‖W‖ ≤ 1 := by
    rw [←hw]
    exact l2_norm_unitary_le_one (ising_suzuki_unitary n 1 h 1)
  have hU : ‖U‖ ≤ 1 := l2_norm_unitary_le_one (ising_ideal_unitary n h)
  have hideal : U^r=NormedSpace.exp (t • hs.sum) := pf_segment_ideal_pow hs.sum t r hr
  have hlocal : ‖W-U‖ ≤ 6*(n : ℝ)*|h|^5 := by
    have he := original_ising_single_step_upper n h hstep
    change ‖(recursiveSuzukiWord hs 1 h 1).prod-U‖ ≤ _ at he
    rwa [hw] at he
  change ‖(recursiveSuzukiWord hs 1 t r).prod-NormedSpace.exp (t • hs.sum)‖ ≤ _
  rw [hfull,←hideal]
  calc
    _ ≤ (r : ℝ)*‖W-U‖ := l2_norm_pow_sub_pow_le W U hW hU r
    _ ≤ (r : ℝ)*(6*(n : ℝ)*|h|^5) := mul_le_mul_of_nonneg_left hlocal hrR.le
    _ = _ := by
      dsimp [h]
      rw [abs_div,abs_of_pos hrR,div_pow]
      field_simp

theorem original_ising_error_le_two (n k : ℕ) (t : ℝ) (r : ℕ) :
    ‖(recursiveSuzukiWord (isingGenerators n) k t r).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ 2 := by
  have hW := l2_norm_unitary_le_one (ising_suzuki_unitary n k t r)
  have hU := l2_norm_unitary_le_one (ising_ideal_unitary n t)
  exact (norm_sub_le _ _).trans (by linarith)

theorem original_ising_uniform_upper (n : ℕ) (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤
      min (6*(n : ℝ)*|t|^5/(r : ℝ)^4) 2 :=
  le_min (original_ising_segmented_upper n t r hr ht) (original_ising_error_le_two n 1 t r)

theorem original_ising_uniform_two_sided (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    min ((n : ℝ)*|t|^5/(40*Real.pi*(r : ℝ)^4)) 1 ≤
      ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ ∧
    ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤
      min (6*(n : ℝ)*|t|^5/(r : ℝ)^4) 2 :=
  ⟨original_ising_uniform_lower n hn t r hr ht,original_ising_uniform_upper n t r hr ht⟩

#print axioms original_ising_single_step_upper
#print axioms original_ising_segmented_upper
#print axioms original_ising_error_le_two
#print axioms original_ising_uniform_upper
#print axioms original_ising_uniform_two_sided
end TrotterConnectedIsingResearch

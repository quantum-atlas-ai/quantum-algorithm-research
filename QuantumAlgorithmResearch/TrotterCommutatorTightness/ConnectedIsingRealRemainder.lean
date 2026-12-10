import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingRealSeries
import QuantumAlgorithmResearch.TrotterCommutatorTightness.PauliFourthOrderCoefficient
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth
/-! The existing generic two-word tail estimate returned to the real action. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Qatlib
open scoped BigOperators Matrix.Norms.L2Operator

theorem real_matching_four_sixth_remainder {n : ℕ} (xs ys : List (SingleParticle n))
    (hc : ∀ j : ℕ, j ≤ 4 → PowerSeries.coeff j (coefficientWord xs) =
      PowerSeries.coeff j (coefficientWord ys)) (t : ℝ) :
    ‖realExpProduct xs t-realExpProduct ys t-
        t^5 • (PowerSeries.coeff 5 (coefficientWord xs)-
          PowerSeries.coeff 5 (coefficientWord ys))‖ ≤
      (Real.exp (|t| * (xs.map norm).sum)*(xs.map norm).sum^6 +
        Real.exp (|t| * (ys.map norm).sum)*(ys.map norm).sum^6)*|t|^6/720 := by
  have hcC : ∀ j : ℕ, j ≤ 4 →
      suzukiSeries (xs.map (realParticleComplexification n)) j =
        suzukiSeries (ys.map (realParticleComplexification n)) j := by
    intro j hj
    rw [←coefficientWord_complexification,←coefficientWord_complexification,hc j hj]
  have h := TrotterPauliResearch.matching_four_sixth_remainder
    (xs.map (realParticleComplexification n)) (ys.map (realParticleComplexification n)) hcC t
  rw [←realParticleComplexification_norm]
  simpa only [map_sub,map_smul,realExpProduct_complexification,
    coefficientWord_complexification,realParticleComplexification_mass] using h

theorem real_taylor_exp_inflation (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1/1000) :
    Real.exp x ≤ (1000/999 : ℝ) := by
  have h := Real.exp_bound_div_one_sub_of_interval hx0 (by linarith : x < 1)
  calc
    _ ≤ 1/(1-x) := h
    _ ≤ 1000/999 := by
      apply (div_le_iff₀ (by linarith : 0 < 1-x)).2
      linarith

theorem real_matching_four_sixth_small {n : ℕ} (xs ys : List (SingleParticle n))
    (hc : ∀ j : ℕ, j ≤ 4 → PowerSeries.coeff j (coefficientWord xs) =
      PowerSeries.coeff j (coefficientWord ys))
    (hx : (xs.map norm).sum ≤ 10) (hy : (ys.map norm).sum ≤ 4)
    (t : ℝ) (ht : |t| ≤ 1/60000) :
    ‖realExpProduct xs t-realExpProduct ys t-
        t^5 • (PowerSeries.coeff 5 (coefficientWord xs)-
          PowerSeries.coeff 5 (coefficientWord ys))‖ ≤ 1400*|t|^6 := by
  have hm0 := general_trotter_mass_nonneg (xs.map (realParticleComplexification n))
  have hn0 := general_trotter_mass_nonneg (ys.map (realParticleComplexification n))
  rw [realParticleComplexification_mass] at hm0 hn0
  have hxsmall : |t| * (xs.map norm).sum ≤ 1/1000 := by
    calc
      _ ≤ (1/60000 : ℝ)*10 := mul_le_mul ht hx hm0 (by norm_num)
      _ ≤ _ := by norm_num
  have hysmall : |t| * (ys.map norm).sum ≤ 1/1000 := by
    calc
      _ ≤ (1/60000 : ℝ)*4 := mul_le_mul ht hy hn0 (by norm_num)
      _ ≤ _ := by norm_num
  have he := real_taylor_exp_inflation _ (mul_nonneg (abs_nonneg _) hm0) hxsmall
  have hf := real_taylor_exp_inflation _ (mul_nonneg (abs_nonneg _) hn0) hysmall
  have hp : (xs.map norm).sum^6 ≤ (10 : ℝ)^6 := by gcongr
  have hq : (ys.map norm).sum^6 ≤ (4 : ℝ)^6 := by gcongr
  have hmp := mul_le_mul he hp (pow_nonneg hm0 _) (by norm_num : 0 ≤ (1000/999 : ℝ))
  have hnq := mul_le_mul hf hq (pow_nonneg hn0 _) (by norm_num : 0 ≤ (1000/999 : ℝ))
  have hconstant :
      (Real.exp (|t| * (xs.map norm).sum)*(xs.map norm).sum^6 +
        Real.exp (|t| * (ys.map norm).sum)*(ys.map norm).sum^6)/720 ≤ 1400 := by
    norm_num at hmp hnq
    linarith
  have h := real_matching_four_sixth_remainder xs ys hc t
  calc
    _ ≤ _ := h
    _ = ((Real.exp (|t| * (xs.map norm).sum)*(xs.map norm).sum^6 +
        Real.exp (|t| * (ys.map norm).sum)*(ys.map norm).sum^6)/720)*|t|^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hconstant (by positivity)

#print axioms real_matching_four_sixth_remainder
#print axioms real_taylor_exp_inflation
#print axioms real_matching_four_sixth_small
end TrotterConnectedIsingResearch

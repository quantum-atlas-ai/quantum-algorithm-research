import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingFifthNorm
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Strict consumers keep the literal real word, normalized coefficient,
empty/single-site boundary and signed-time convention visible. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
namespace FifthCoefficientTests
open scoped Matrix.Norms.L2Operator

theorem original_coefficient_type (n : ℕ) :
    PowerSeries.coeff 5 ((realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1).map
      (fun K => coefficientExp K 1)).prod -
      (1/120 : ℝ) • (fieldMatrix n+bondMatrix n)^5 =
      fifthLieCombination (fieldMatrix n) (bondMatrix n)
        (1/24000 - (13/36000)*Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0 -
          (127/144000)*(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0)^2)
        (-1/6000 + (13/9000)*Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0 +
          (127/36000)*(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0)^2)
        (-1/12000 + (13/18000)*Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0 -
          (31/9000)*(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0)^2)
        (1/4000 - (13/6000)*Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0 -
          (4/1125)*(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0)^2)
        (-1/4000 + (13/6000)*Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0 -
          (31/3000)*(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0)^2)
        (-1/6000 + (13/9000)*Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0 +
          (1/18000)*(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0)^2) :=
  actual_fourth_fifth_lie n

theorem original_lower_coefficients (n j : ℕ) (hj : j ≤ 4) :
    PowerSeries.coeff j (coefficientWord
      (realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1)) =
      ((j.factorial : ℝ)⁻¹) • (fieldMatrix n+bondMatrix n)^j := by
  rw [realSuzuki_fourth_coefficient_series]
  apply fourth_coefficients_through_four _ _ _ _ j hj
  have hc := Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale_order_condition 0
  norm_num only [Nat.mul_zero, Nat.zero_add] at hc
  nlinarith only [hc]

theorem original_norm_type (n : ℕ) :
    ‖PowerSeries.coeff 5 ((realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1).map
      (fun K => coefficientExp K 1)).prod -
      (1/120 : ℝ) • (fieldMatrix n+bondMatrix n)^5‖ < 5 := actual_fourth_fifth_norm n

theorem empty_chain_coefficient :
    PowerSeries.coeff 5 (coefficientWord
      (realSuzukiGenerators [fieldMatrix 0,bondMatrix 0] 1)) -
      (1/120 : ℝ) • (fieldMatrix 0+bondMatrix 0)^5 = 0 := by
  ext p
  exact Fin.elim0 p.1

theorem single_site_coefficient :
    PowerSeries.coeff 5 (coefficientWord
      (realSuzukiGenerators [fieldMatrix 1,bondMatrix 1] 1)) -
      (1/120 : ℝ) • (fieldMatrix 1+bondMatrix 1)^5 = 0 := by
  rw [actual_fourth_fifth_lie]
  have hB : bondMatrix 1 = 0 := by simp [bondMatrix]
  simp [hB, fourthFifthLie, fifthLieCombination, Ring.lie_def]

theorem fifth_coefficient_normalization :
    PowerSeries.coeff 5 (coefficientExp (1 : ℝ) 1) = 1/120 ∧
      PowerSeries.coeff 5 (coefficientExp (1 : ℝ) 1) ≠ 1 := by
  norm_num [Nat.factorial]

theorem fifth_coefficient_negative_time {n : ℕ} (K : SingleParticle n) :
    PowerSeries.coeff 5 (coefficientExp K (-1)) = -(1/120 : ℝ) • K^5 := by
  norm_num [Nat.factorial]

#print axioms original_coefficient_type
#print axioms original_lower_coefficients
#print axioms original_norm_type
#print axioms empty_chain_coefficient
#print axioms single_site_coefficient
#print axioms fifth_coefficient_normalization
#print axioms fifth_coefficient_negative_time
end FifthCoefficientTests
end TrotterConnectedIsingResearch

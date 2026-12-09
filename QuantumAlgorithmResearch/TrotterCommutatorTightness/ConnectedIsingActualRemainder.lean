import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingRealRemainder
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingOnsiteTrace
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! A genuine small-window sixth remainder for the same actual macro coefficient. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem coefficientWord_singleton {n : ℕ} (K : SingleParticle n) (j : ℕ) :
    PowerSeries.coeff j (coefficientWord [K]) = ((j.factorial : ℝ)⁻¹) • K^j := by
  simp [coefficientWord,coefficientExp_coeff,one_div]

theorem ising_macro_matching_four (n j : ℕ) (hj : j ≤ 4) :
    PowerSeries.coeff j (coefficientWord
      (realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1)) =
      PowerSeries.coeff j (coefficientWord [fieldMatrix n+bondMatrix n]) := by
  rw [realSuzuki_fourth_coefficient_series,coefficientWord_singleton]
  apply fourth_coefficients_through_four _ _ _ _ j hj
  have hc := Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale_order_condition 0
  norm_num only [Nat.mul_zero,Nat.zero_add] at hc
  nlinarith only [hc]

theorem actual_ising_sixth_remainder (n : ℕ) (t : ℝ) (ht : |t| ≤ 1/60000) :
    ‖realExpProduct (realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1) t -
        NormedSpace.exp (t • (fieldMatrix n+bondMatrix n)) -
        t^5 • isingFifthCoefficient n‖ ≤ 1400*|t|^6 := by
  have hx : ((realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1).map norm).sum ≤ 10 := by
    linarith [actual_fourth_group_mass_le n]
  have hy : (([fieldMatrix n+bondMatrix n] : List (SingleParticle n)).map norm).sum ≤ 4 := by
    simpa using groupedHamiltonian_norm_le_four n
  have h := real_matching_four_sixth_small
    (realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1) [fieldMatrix n+bondMatrix n]
    (ising_macro_matching_four n) hx hy t ht
  have hw : realExpProduct [fieldMatrix n+bondMatrix n] t =
      NormedSpace.exp (t • (fieldMatrix n+bondMatrix n)) := by simp [realExpProduct]
  have hc : PowerSeries.coeff 5 (coefficientWord [fieldMatrix n+bondMatrix n]) =
      (1/120 : ℝ) • (fieldMatrix n+bondMatrix n)^5 := by
    rw [coefficientWord_singleton]
    norm_num [Nat.factorial]
  simpa only [hw,hc,isingFifthCoefficient] using h

theorem original_ising_single_step_sixth_remainder (n : ℕ) (t : ℝ)
    (ht : |t| ≤ 1/60000) :
    ‖realExpProduct (realSuzukiGenerators (singleParticleGenerators n) 1) t -
        NormedSpace.exp (t • (fieldMatrix n+bondMatrix n)) -
        t^5 • isingFifthCoefficient n‖ ≤ 1400*|t|^6 := by
  rw [ising_singleParticle_grouped_product]
  exact actual_ising_sixth_remainder n t ht

#print axioms coefficientWord_singleton
#print axioms ising_macro_matching_four
#print axioms actual_ising_sixth_remainder
#print axioms original_ising_single_step_sixth_remainder
end TrotterConnectedIsingResearch

import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.WeightedFifthCoefficient
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingGroupedWord
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingWeightedJet
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! The actual normalized fifth coefficient, via weighted Strang defects. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch

variable {R : Type} [Ring R] [Algebra ℝ R]

theorem realSuzuki_fourth_coefficient_series {n : ℕ} (A B : SingleParticle n) :
    coefficientWord (realSuzukiGenerators [A,B] 1) =
      fourthCoefficientSeries A B (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0) := by
  have hblock (c : ℝ) :
      coefficientWord ((realSuzukiGenerators [A,B] 0).map (fun K => c • K)) =
        strangCoefficientSeries A B c := by
    have hc : c*(1/2 : ℝ) = c/2 := by ring
    simpa only [realSuzukiGenerators, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
      List.cons_append, List.map_append, smul_smul, hc] using coefficientWord_strang A B c
  change coefficientWord (_ ++ _ ++ _ ++ _ ++ _) = _
  simp only [coefficientWord_append, hblock, fourthCoefficientSeries]

theorem actual_fourth_fifth_defect (n : ℕ) :
    PowerSeries.coeff 5 (coefficientWord
      (realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1)) -
      (1/120 : ℝ) • (fieldMatrix n+bondMatrix n)^5 =
      fifthLambda (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0) •
        strangDefectFive (fieldMatrix n) (bondMatrix n) +
      fifthKappa (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0) •
        ((fieldMatrix n+bondMatrix n)^2 * strangDefectThree (fieldMatrix n) (bondMatrix n) -
          2 • ((fieldMatrix n+bondMatrix n) *
            strangDefectThree (fieldMatrix n) (bondMatrix n) * (fieldMatrix n+bondMatrix n)) +
          strangDefectThree (fieldMatrix n) (bondMatrix n) * (fieldMatrix n+bondMatrix n)^2) := by
  rw [realSuzuki_fourth_coefficient_series]
  apply fourth_fifth_defect
  have hc := Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale_order_condition 0
  norm_num only [Nat.mul_zero, Nat.zero_add] at hc
  nlinarith only [hc]

#print axioms fourthWeightedJet_parameters
#print axioms fourth_coefficient_weightedJet
#print axioms fourth_fifth_defect
#print axioms fourth_coefficients_through_four
#print axioms realSuzuki_fourth_coefficient_series
#print axioms actual_fourth_fifth_defect
end TrotterConnectedIsingResearch

import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.WeightedFifthLie
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingFifthCoefficient
import Mathlib.Algebra.Lie.OfAssociative
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! A universal Lie identity for the same normalized fifth coefficient. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
variable {R : Type} [Ring R] [Algebra ℝ R]

theorem actual_fourth_fifth_lie (n : ℕ) :
    PowerSeries.coeff 5 (coefficientWord
      (realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1)) -
      (1/120 : ℝ) • (fieldMatrix n+bondMatrix n)^5 =
      fourthFifthLie (fieldMatrix n) (bondMatrix n) (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0) := by
  rw [realSuzuki_fourth_coefficient_series]
  apply fourth_fifth_defect_lie
  have hc := Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale_order_condition 0
  norm_num only [Nat.mul_zero, Nat.zero_add] at hc
  nlinarith only [hc]

#print axioms strangDefectThree_lie
#print axioms strangDefectFive_lie
#print axioms strang_transport_lie
#print axioms fourth_fifth_defect_lie
#print axioms actual_fourth_fifth_lie
end TrotterConnectedIsingResearch

import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingFifthExtensive
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingFifthNorm
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Strict actual-coefficient consumers and boundary negative controls. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
namespace FifthPairingTests
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem literal_coefficient_mass (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ)/20 ≤ ∑ j : Fin n,
      |(PowerSeries.coeff 5 ((realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1).map
          (fun K => coefficientExp K 1)).prod -
        (1/120 : ℝ) • (fieldMatrix n+bondMatrix n)^5) (j,false) (j,true)| :=
  isingFifthCoefficient_onsite_mass n hn

theorem literal_signed_pairing (n : ℕ) (hn : 2 ≤ n) :
    (∑ j : Fin n, isingFifthCoefficient n (j,false) (j,true)) =
      -2*(2*(1/375 - (26/1125)*Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0 +
          (83/375)*(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0)^2) +
        ((n : ℝ)-2)*(-4/375 + (104/1125)*Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0 +
          (56/125)*(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0)^2)) :=
  isingFifthCoefficient_pairing n hn

theorem same_actual_coefficient_bounds (n : ℕ) (hn : 2 ≤ n) :
    ‖isingFifthCoefficient n‖ < 5 ∧
      (n : ℝ)/20 ≤ ∑ j : Fin n, |isingFifthCoefficient n (j,false) (j,true)| :=
  ⟨actual_fourth_fifth_norm n,isingFifthCoefficient_onsite_mass n hn⟩

theorem empty_mass : (∑ j : Fin 0, |isingFifthCoefficient 0 (j,false) (j,true)|) = 0 := by
  simp

theorem single_site_mass : (∑ j : Fin 1, |isingFifthCoefficient 1 (j,false) (j,true)|) = 0 := by
  have hB : bondMatrix 1=0 := by simp [bondMatrix]
  simp [isingFifthCoefficient_eq_lie,hB,fourthFifthLie,fifthLieCombination,Ring.lie_def]

theorem two_site_pairing :
    (∑ j : Fin 2, isingFifthCoefficient 2 (j,false) (j,true)) =
      -4*isingBoundaryCoefficient (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0) := by
  rw [isingFifthCoefficient_pairing 2 (by norm_num)]
  norm_num
  ring

theorem single_site_sixth_trace :
    trace (fieldMatrix 1*⁅⁅⁅⁅fieldMatrix 1,bondMatrix 1⁆,bondMatrix 1⁆,
      bondMatrix 1⁆,bondMatrix 1⁆) = 0 := by
  have hB : bondMatrix 1=0 := by simp [bondMatrix]
  simp [hB,Ring.lie_def]

theorem single_site_affine_formula_invalid :
    trace (fieldMatrix 1*⁅⁅⁅⁅fieldMatrix 1,bondMatrix 1⁆,bondMatrix 1⁆,
      bondMatrix 1⁆,bondMatrix 1⁆) ≠ -1024*(1 : ℝ)+1792 := by
  rw [single_site_sixth_trace]
  norm_num

theorem zeroth_power_trace_nonzero :
    trace ((fieldMatrix 1*bondMatrix 1)^0) = (2 : ℝ) := by
  norm_num [Matrix.trace_one,MajoranaIndex]

#print axioms literal_coefficient_mass
#print axioms literal_signed_pairing
#print axioms same_actual_coefficient_bounds
#print axioms empty_mass
#print axioms single_site_mass
#print axioms two_site_pairing
#print axioms single_site_sixth_trace
#print axioms single_site_affine_formula_invalid
#print axioms zeroth_power_trace_nonzero
end FifthPairingTests
end TrotterConnectedIsingResearch

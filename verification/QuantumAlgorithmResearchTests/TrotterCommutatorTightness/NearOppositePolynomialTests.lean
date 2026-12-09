import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeUniformRemainder
/-! Strict literal consumers for the saved perturbation-window/tail checkpoint. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterNearOppositePolynomialTests
open Matrix Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
open TrotterNearOppositeResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

private def X : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I,0;0,-Complex.I]
private def Y : Matrix (Fin 2) (Fin 2) ℂ := !![0,Complex.I;Complex.I,0]
private def A (ε : ℝ) := (1/2 : ℝ) • (X+ε • Y)
private def B (ε : ℝ) := (1/2 : ℝ) • (-X+ε • Y)
private def D (k : ℕ) (ε : ℝ) :=
  suzukiSeries (recursiveSuzukiGenerators [A ε,B ε] k) (2*k+3) -
    (((2*k+3).factorial : ℝ)⁻¹) • (ε • Y)^(2*k+3)

private theorem defect_eq (k : ℕ) (ε : ℝ) : normalizedDefect k ε=D k ε := by
  unfold normalizedDefect
  rw [near_sum,nearA_eq,nearB_eq]
  rfl

theorem literal_window_bound (k : ℕ) (ε : ℝ) (he : |ε| ≤ perturbationWindow k) :
    |ε| * leadingConstant k/2 ≤ ‖D k ε‖ ∧
      ‖D k ε‖ ≤ |ε| * coefficientEnvelope k (2*k+3) := by
  simpa only [defect_eq] using! normalizedDefect_two_sided k ε he

theorem literal_all_degree_epsilon (k n : ℕ) (ε : ℝ) (he : |ε| ≤ 1) :
    ‖suzukiSeries (recursiveSuzukiGenerators [A ε,B ε] k) n -
        ((n.factorial : ℝ)⁻¹) • (ε • Y)^n‖ ≤
      |ε| * ((coefficientMassBound k^n+1)/(n.factorial : ℝ)) := by
  simpa only [timeErrorCoefficient,nearA_eq,nearB_eq,axisX,axisY,
    TrotterPauliResearch.iX,TrotterPauliResearch.iZ,A,B,X,Y,coefficientEnvelope] using!
      timeErrorCoefficient_epsilon_bound k n ε he

theorem literal_all_degree_zero (k n : ℕ) :
    suzukiSeries (recursiveSuzukiGenerators [A 0,B 0] k) n=if n=0 then 1 else 0 := by
  simpa only [nearA_eq,nearB_eq,axisX,axisY,TrotterPauliResearch.iX,TrotterPauliResearch.iZ,
    A,B,X,Y] using! actual_coefficient_zero_epsilon k n

theorem literal_original_tail (k : ℕ) (ε h : ℝ) (he : |ε| ≤ 1)
    (hh : |h| ≤ 1/coefficientMassBound k) :
    ‖(recursiveSuzukiWord [A ε,B ε] k h 1).prod -
        NormedSpace.exp (h • (ε • Y)) - h^(2*k+3) • D k ε‖ ≤
      |ε| * remainderMassBound k * |h|^(2*k+4) := by
  have htail := original_near_uniform_remainder k ε h he hh
  rw [near_sum] at htail
  simpa only [defect_eq,nearA_eq,nearB_eq,axisX,axisY,
    TrotterPauliResearch.iX,TrotterPauliResearch.iZ,A,B,X,Y] using! htail

theorem lowest_order_explicit_window : perturbationWindow 0=1/72 := perturbationWindow_zero

theorem lowest_order_both_signs :
    (1/3456 : ℝ) ≤ ‖D 0 (1/72)‖ ∧ (1/3456 : ℝ) ≤ ‖D 0 (-1/72)‖ := by
  have hp := (literal_window_bound 0 (1/72) (by rw [perturbationWindow_zero]; norm_num)).1
  have hn := (literal_window_bound 0 (-1/72) (by rw [perturbationWindow_zero]; norm_num)).1
  constructor
  · calc
      (1/3456 : ℝ)=|(1/72 : ℝ)| * leadingConstant 0/2 := by rw [leadingConstant_zero]; norm_num
      _ ≤ _ := hp
  · calc
      (1/3456 : ℝ)=|(-1/72 : ℝ)| * leadingConstant 0/2 := by rw [leadingConstant_zero]; norm_num
      _ ≤ _ := hn

theorem ideal_input_mass_one : polynomialMass (polynomialA+polynomialB)=1 := by
  rw [polynomial_input_sum,polynomialMass_monomial]
  exact TrotterPauliResearch.pauli_generator_norms.1

theorem literal_raw_visits (k : ℕ) (ε h : ℝ) :
    (recursiveSuzukiWord [A ε,B ε] k h 1).length=4*5^k := by
  have hl := (recursive_suzuki_length_and_mass (Fin 2) [A ε,B ε] k).1
  simpa [recursiveSuzukiWord] using! hl

#print axioms literal_window_bound
#print axioms literal_all_degree_epsilon
#print axioms literal_all_degree_zero
#print axioms literal_original_tail
#print axioms lowest_order_explicit_window
#print axioms lowest_order_both_signs
#print axioms ideal_input_mass_one
#print axioms literal_raw_visits
end TrotterNearOppositePolynomialTests

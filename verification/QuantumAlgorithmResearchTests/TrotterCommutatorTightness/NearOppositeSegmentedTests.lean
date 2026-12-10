import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeSegmented
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! Literal matrix and boundary consumers for all-order centered transport. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterNearOppositeSegmentedTests
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator

private def X : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I,0;0,-Complex.I]
private def Y : Matrix (Fin 2) (Fin 2) ℂ := !![0,Complex.I;Complex.I,0]
private def A (ε : ℝ) := (1/2 : ℝ) • (X+ε • Y)
private def B (ε : ℝ) := (1/2 : ℝ) • (-X+ε • Y)
private def defect (k : ℕ) (ε : ℝ) :=
  suzukiSeries (recursiveSuzukiGenerators [A ε,B ε] k) (2*k+3) -
    (((2*k+3).factorial : ℝ)⁻¹) • (ε • Y)^(2*k+3)

private theorem defect_eq (k : ℕ) (ε : ℝ) : normalizedDefect k ε=defect k ε := by
  unfold normalizedDefect
  rw [near_sum,nearA_eq,nearB_eq]
  rfl

theorem literal_centered_transport (k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (he : |ε| ≤ 1) (ht : |t| ≤ 1/coefficientMassBound k) :
    ‖(recursiveSuzukiWord [A ε,B ε] k t r).prod - NormedSpace.exp (t • (ε • Y)) -
      ((r : ℝ)*(t/(r : ℝ))^(2*k+3)) • defect k ε‖ ≤
        |ε| *transportMassBound k*|t|^(2*k+4)/(r : ℝ)^(2*k+2) := by
  have h := original_near_centered_transport k r ε t hr he ht
  rw [near_sum] at h
  have hs : |ε| *transportMassBound k*|t| *stepScale k t r =
      |ε| *transportMassBound k*|t|^(2*k+4)/(r : ℝ)^(2*k+2) := by
    rw [stepScale,show 2*k+4=(2*k+3)+1 by omega,pow_succ |t| (2*k+3)]
    ring
  rw [hs] at h
  simpa only [defect_eq,nearA_eq,nearB_eq,axisX,axisY,TrotterPauliResearch.iX,
    TrotterPauliResearch.iZ,A,B,X,Y] using! h

theorem literal_all_order_two_sided (k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (he : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    |ε| *leadingConstant k/4*(|t|^(2*k+3)/(r : ℝ)^(2*k+2)) ≤
        ‖(recursiveSuzukiWord [A ε,B ε] k t r).prod-NormedSpace.exp (t • (ε • Y))‖ ∧
      ‖(recursiveSuzukiWord [A ε,B ε] k t r).prod-NormedSpace.exp (t • (ε • Y))‖ ≤
        |ε| *simulationMassBound k*(|t|^(2*k+3)/(r : ℝ)^(2*k+2)) := by
  have h := original_near_segmented_two_sided k r ε t hr he ht
  rw [near_sum] at h
  simpa only [nearA_eq,nearB_eq,axisX,axisY,TrotterPauliResearch.iX,
    TrotterPauliResearch.iZ,A,B,X,Y,stepScale] using! h

theorem explicit_lowest_time_window : totalTimeWindow 0=1/420 := by
  norm_num [totalTimeWindow,transportMassBound,simulationMassBound,remainderMassBound,
    coefficientMassBound,coefficientEnvelope,leadingConstant]

theorem both_perturbation_signs_all_steps (r : ℕ) (t : ℝ) (hr : 0 < r)
    (ht : |t| ≤ 1/420) :
    (1/6912 : ℝ)*|t|^3/(r : ℝ)^2 ≤
        ‖(recursiveSuzukiWord [A (1/72),B (1/72)] 0 t r).prod -
          NormedSpace.exp (t • ((1/72 : ℝ) • Y))‖ ∧
      (1/6912 : ℝ)*|t|^3/(r : ℝ)^2 ≤
        ‖(recursiveSuzukiWord [A (-1/72),B (-1/72)] 0 t r).prod -
          NormedSpace.exp (t • ((-1/72 : ℝ) • Y))‖ := by
  have hp := (literal_all_order_two_sided 0 r (1/72) t hr
    (by rw [perturbationWindow_zero]; norm_num) (by rwa [explicit_lowest_time_window])).1
  have hn := (literal_all_order_two_sided 0 r (-1/72) t hr
    (by rw [perturbationWindow_zero]; norm_num) (by rwa [explicit_lowest_time_window])).1
  constructor
  · convert hp using 1
    norm_num [leadingConstant_zero]
    ring
  · convert hn using 1
    norm_num [leadingConstant_zero]
    ring

theorem literal_error_small (k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (he : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    ‖(recursiveSuzukiWord [A ε,B ε] k t r).prod - NormedSpace.exp (t • (ε • Y))‖ ≤ 1/8 := by
  have h := original_near_segmented_small k r ε t hr he ht
  rw [near_sum] at h
  simpa only [nearA_eq,nearB_eq,axisX,axisY,TrotterPauliResearch.iX,
    TrotterPauliResearch.iZ,A,B,X,Y] using! h

theorem zero_perturbation_is_exact (k r : ℕ) (t : ℝ) (hr : 0 < r)
    (ht : |t| ≤ totalTimeWindow k) :
    (recursiveSuzukiWord [A 0,B 0] k t r).prod=1 := by
  have he : |(0 : ℝ)| ≤ perturbationWindow k := by simpa using! (perturbationWindow_pos k).le
  have h := (literal_all_order_two_sided k r 0 t hr he ht).2
  apply sub_eq_zero.mp
  simpa [norm_le_zero_iff] using! h

theorem zero_time_charges_all_positions (k r : ℕ) (ε : ℝ) :
    (recursiveSuzukiWord [A ε,B ε] k 0 r).prod=1 ∧
      (recursiveSuzukiWord [A ε,B ε] k 0 r).length=4*5^k*r := by
  have hl := (recursive_suzuki_length_and_mass (Fin 2) [A ε,B ε] k).1
  constructor
  · simp [recursiveSuzukiWord]
  · simp [recursiveSuzukiWord,hl]
    ring

theorem zero_steps_not_in_transport_contract (k : ℕ) (ε t : ℝ) :
    recursiveSuzukiWord [A ε,B ε] k t 0=[] := by simp [recursiveSuzukiWord]

#print axioms literal_centered_transport
#print axioms literal_all_order_two_sided
#print axioms explicit_lowest_time_window
#print axioms both_perturbation_signs_all_steps
#print axioms literal_error_small
#print axioms zero_perturbation_is_exact
#print axioms zero_time_charges_all_positions
#print axioms zero_steps_not_in_transport_contract
end TrotterNearOppositeSegmentedTests

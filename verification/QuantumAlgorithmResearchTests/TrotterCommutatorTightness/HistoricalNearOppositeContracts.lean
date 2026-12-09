import QuantumAlgorithmResearch.TrotterCommutatorTightness.HistoricalNearOppositeHelpers
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedNativeWord

/-!

# Complete historical types and universe-polymorphic embedding consumers
-/

set_option autoImplicit false
noncomputable section
open Matrix TrotterNearOppositeResearch TrotterLongRangeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingAugmentedSDP
open scoped Classical BigOperators Matrix.Norms.L2Operator

example (k : ℕ) :
    totalTimeWindow k ≤ 1 ∧ totalTimeWindow k ≤ 1/coefficientMassBound k ∧
    totalTimeWindow k ≤ leadingConstant k/(4*transportMassBound k) ∧
    totalTimeWindow k ≤ 1/(8*simulationMassBound k) := by
  exact totalTimeWindow_bounds k

example (k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    |ε| * leadingConstant k/4 * (|t|^(2*k+3)/(r : ℝ)^(2*k+2)) ≤
      ‖(recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod -
        NormedSpace.exp (t • (nearA ε+nearB ε))‖ ∧
    ‖(recursiveSuzukiWord [nearA ε,nearB ε] k t r).prod -
        NormedSpace.exp (t • (nearA ε+nearB ε))‖ ≤
      min (|ε| * simulationMassBound k * (|t|^(2*k+3)/(r : ℝ)^(2*k+2))) (1/8) := by
  exact original_near_segmented_bounds k r ε t hr hε ht

example (ps : List (Polynomial LocalMatrix)) (ε : ℝ)
    (hε : |ε| ≤ 1) : suzukiMass (ps.map (polynomialEval ε)) ≤ polynomialListMass ps := by
  exact polynomialEval_listMass ps ε hε

example (k : ℕ) (ε h : ℝ) :
    suzukiExponentialWord (recursiveSuzukiGenerators [nearA ε,nearB ε] k) h ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
  exact near_word_unitary k ε h

example (ε h : ℝ) :
    NormedSpace.exp (h • (ε • axisY)) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  exact near_ideal_unitary ε h

example (k : ℕ) (ε h : ℝ) (hε : |ε| ≤ 1) :
    ‖suzukiExponentialWord (recursiveSuzukiGenerators [nearA ε,nearB ε] k) h-1‖ ≤
      coefficientMassBound k * |h| := by
  exact near_word_increment k ε h hε

example (ε h : ℝ) (hε : |ε| ≤ 1) :
    ‖NormedSpace.exp (h • (ε • axisY))-1‖ ≤ |h| := by
  exact near_ideal_increment ε h hε

universe u v

example {K : Type u} {P : Type v} [Fintype K] [Fintype P]
    [DecidableEq K] [DecidableEq P] (w : K ↪ P) (k : K)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    embedSelected w (embedOneQubit k A) = embedOneQubit (w k) A := by
  exact embedSelected_one_wire w k A

private def liftedWire : ULift.{1} (Fin 2) ↪ ULift.{2} (Fin 2) where
  toFun x := ⟨x.down⟩
  inj' := by
    intro x y h
    cases x
    cases y
    cases h
    rfl

example (k : ULift.{1} (Fin 2)) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    embedSelected liftedWire (embedOneQubit k A) = embedOneQubit (liftedWire k) A := by
  exact embedSelected_one_wire liftedWire k A

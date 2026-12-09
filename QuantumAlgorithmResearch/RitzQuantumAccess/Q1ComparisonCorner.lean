import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonSemantics
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
# Physical threshold frame and actual uniform Hadamard preparation

The delta frame retains the threshold register and initializes the sample,
work and dummy wires to zero. Hadamard entries are obtained from the same
actual physical local gate list, without a state preparation oracle.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Qatlib Matrix
open scoped BigOperators

@[simp] theorem q1_comparison_input_mwire (b : ℕ) (m u : Reg b) (q : Bool)
    (i : Fin b) : q1ComparisonInput b m u q (q1ComparisonMWire b i) = m i := by
  simp [q1ComparisonInput, q1ComparisonMWire, i.isLt]

@[simp] theorem q1_comparison_input_uwire (b : ℕ) (m u : Reg b) (q : Bool)
    (i : Fin b) : q1ComparisonInput b m u q (q1ComparisonUWire b i) = u i := by
  have hnot : ¬ b + i.val < b := by omega
  have hlt : b + i.val < 2*b := by have := i.isLt; omega
  simp [q1ComparisonInput, q1ComparisonUWire, hnot, hlt]

theorem q1_comparison_frame_input_injective (b : ℕ) :
    Function.Injective (fun m : Reg b => q1ComparisonInput b m (ZeroStr b) false) := by
  intro m n h
  funext i
  have hi := congrFun h (q1ComparisonMWire b i)
  simpa using hi

/-- Actual delta frame; no comparison correctness assumption is used. -/
theorem q1_comparison_frame_isometry (b : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1ComparisonFrame b) := by
  classical
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext m n
  have hinj := q1_comparison_frame_input_injective b
  by_cases hmn : m = n
  · subst n
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, q1ComparisonFrame]
  · have hinputs : q1ComparisonInput b m (ZeroStr b) false ≠
        q1ComparisonInput b n (ZeroStr b) false := fun h => hmn (hinj h)
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, q1ComparisonFrame,
      hmn, hinputs, eq_comm]

private theorem q1_reflection_hadamards_local {n : ℕ} (ws : List (Fin n)) :
    reflectionProgramMatrix (ws.map fun w => Sum.inl (w, Hadamard)) =
      localProgramMatrix (ws.map Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.LocalQFTGate.h) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, reflectionProgramMatrix, localProgramMatrix_cons, ih]
    congr 1
    ext x y
    rw [reflectionGateMatrix, wireGate_apply, localGateMatrix_h]

private theorem q1_comparison_uwire_injective (b : ℕ) :
    Function.Injective (q1ComparisonUWire b) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [q1ComparisonUWire] at hv
  omega

/-- Exact preparation matrix of the actual u-wire H program, obtained from
`localProgramMatrix_map_h` after converting the real ReflectionGate list. -/
theorem q1_comparison_hadamard_matrix (b : ℕ)
    (x y : Reg (Q1ComparisonWires b)) :
    reflectionProgramMatrix (q1ComparisonHadamardSteps b) x y =
      if (∀ k : Fin (Q1ComparisonWires b),
          k ∉ (List.finRange b).map (q1ComparisonUWire b) → x k = y k)
      then (((List.finRange b).map (q1ComparisonUWire b)).map
        fun w => Hadamard (x w) (y w)).prod
      else 0 := by
  have hnd : ((List.finRange b).map (q1ComparisonUWire b)).Nodup :=
    (List.nodup_finRange b).map (q1_comparison_uwire_injective b)
  have he : q1ComparisonHadamardSteps b =
      ((List.finRange b).map (q1ComparisonUWire b)).map
        (fun w => Sum.inl (w, Hadamard)) := by
    simp [q1ComparisonHadamardSteps, List.map_map, Function.comp_def]
  rw [he, q1_reflection_hadamards_local]
  exact localProgramMatrix_map_h _ hnd x y

end QuantumAlgorithmResearch.RitzQuantumAccess

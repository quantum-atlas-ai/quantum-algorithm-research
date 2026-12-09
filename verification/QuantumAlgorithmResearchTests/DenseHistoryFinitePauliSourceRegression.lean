import QuantumAlgorithmResearch.DenseHistory.FinitePauliControlledSource
import QuantumAlgorithmResearch.DenseHistory.FinitePauliComparisonAction
import QuantumAlgorithmResearch.DenseHistory.PauliSparseSemantics
import QuantumAlgorithmResearch.DenseHistory.PauliSourceBudget
import QuantumAlgorithmResearch.DenseHistory.TaylorSourceSubstitution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual source words and finite-data boundary consumers. The controlled
matrix is the actual ordinary source, without asserting a still missing
original-H corner or an unproved source/compiler bias. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryFinitePauliSourceRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical Matrix.Norms.L2Operator

-- This catches truncation toward zero and incorrect abs-before-rounding.
example : PauliDyadicWeights.numerator 0 (-1/10) = -1 := by
  norm_num [PauliDyadicWeights.numerator_eq_integer_division]

private def fixture : PauliDyadicWeights.Packet 2 :=
  PauliDyadicWeights.produce 2 2 (by omega) 3
    (fun j => if j=0 then 3/5 else -1/10) (fun _ => -1/2)

example : PauliDyadicWeights.weights fixture=[4,1,4] := by
  norm_num [fixture,PauliDyadicWeights.weights,PauliDyadicWeights.produce,
    PauliDyadicWeights.retainedEntries,PauliDyadicWeights.weight,
    PauliDyadicWeights.numerator_eq_integer_division,List.ofFn_succ]

example : PauliDyadicWeights.signs fixture=[false,true,true] := by
  norm_num [fixture,PauliDyadicWeights.signs,PauliDyadicWeights.produce,
    PauliDyadicWeights.retainedEntries,PauliDyadicWeights.negative,
    PauliDyadicWeights.numerator_eq_integer_division,List.ofFn_succ]

-- Full-space source control: no clean-work or source-output assumption.
example {n : ℕ} (p : PauliDyadicWeights.Packet n) (kH : ℕ) :
    relabelGate (FinitePauliControlPrefix.readEquiv
        (FinitePauliSourceWord.wireCount (FinitePauliSourceWord.labelWidth p) n))
      (reflectionProgramMatrix ((FinitePauliSourceWord.controlled p kH).map
        TaylorFiniteInstructions.interpret)) =
      controlOracle (reflectionProgramMatrix ((FinitePauliSourceWord.ordinary p kH).map
        TaylorFiniteInstructions.interpret)) :=
  FinitePauliControlledSource.controlled_source_matrix p kH

-- Both source directions expand, including literal inverse gates, with no queries left.
example {N : ℕ} (source : List (TaylorFiniteInstructions.Instruction N))
    (word : List (TaylorQueryInstructions.Instruction N)) :
    adjointQueryCount (TaylorQueryInstructions.compile (TaylorSourceSubstitution.substitute source word))=0 ∧
      adjointGateCount (TaylorQueryInstructions.compile (TaylorSourceSubstitution.substitute source word))=
        adjointGateCount (TaylorQueryInstructions.compile word)+
          adjointQueryCount (TaylorQueryInstructions.compile word)*source.length :=
  TaylorSourceSubstitution.compiled_resources source word

-- The actual equality word restores the same clean prefix after literal inversion.
example (q n j : ℕ) (s : Reg (FinitePauliSourceWord.wireCount q n)) (x : Reg q) :
    Run 1 (reflectionCompile ((TaylorFiniteInstructions.wordAdjoint
      (FinitePauliSourceWord.comparator q n j)).map TaylorFiniteInstructions.interpret))
      (Qatlib.Foundations.PureStateMath.Ket (FinitePauliComparisonAction.filledInput q n s x
        (FinitePauliComparisonAction.equalityValue q j x)))=
      Qatlib.Foundations.PureStateMath.Ket (FinitePauliComparisonAction.cleanInput q n s x) :=
  FinitePauliComparisonAction.comparator_inverse_basis q n j s x

example (j : ℕ) (x : Reg 0) :
    FinitePauliComparisonAction.equalityValue 0 j x=decide (0=j) :=
  FinitePauliComparisonAction.zero_width_value j x

-- Rounding is charged to the original cut before comparing actual source scales.
example (n R : ℕ) (hRn : R≤n) (κ : ℚ) (h J : ℕ → ℚ) (hκ : 0<κ)
    (α : ℝ) (hα : ‖PauliSourceBudget.originalCut n R h J‖≤α) :
    (PauliSourceBudget.sourceScale n R hRn κ h J:ℝ)+(κ:ℝ)≤2*α+2*(κ:ℝ) :=
  PauliSourceBudget.common_clock_bound n R hRn κ h J hκ α hα

end QuantumAlgorithmResearchTests.DenseHistoryFinitePauliSourceRegression

import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! Actual finite array -> descriptors -> neighboring words -> full Run.
Zero payloads remain charged; the empty-chain word has no physical address. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaTailWordRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open TaylorFiniteInstructions FiniteKnownControlWord BoundaryMajoranaTailWord
open scoped Classical Matrix.Norms.L2Operator

example {n : ℕ} (x : Input n) (b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    Run 1 (reflectionCompile ((instructions x b).map interpret)) ψ=
      rotationProduct x (BoundaryMajoranaTailData.produce x.v b)*ᵥψ ∧
        QueryCount (reflectionCompile ((instructions x b).map interpret))=0 ∧
          GateCount (reflectionCompile ((instructions x b).map interpret)) ≤ 9*(2*n-1) := by
  have hr := instructions_resources x b
  exact ⟨instructions_run x b ψ,hr.2.2.1,hr.2.2.2.1.trans_le hr.2.2.2.2⟩

example {n : ℕ} (x : Input n) (b : ℕ) :
    matrix (inverseInstructions x b)*matrix (instructions x b)=1 ∧
      matrix (instructions x b)*matrix (inverseInstructions x b)=1 :=
  inverse_cancel x b

example (x : Input 0) (b : ℕ) : instructions x b=[] := instructions_zero x b

-- The all-zero two-coordinate vector retains its five actual identity tags.
example (b : ℕ) :
    (instructions ({v:=#[0,0],size_eq:=rfl} : Input 1) b).length=5 := by rfl

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaTailWordRegression

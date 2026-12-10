import QuantumAlgorithmResearch.DenseHistory.ClockWeightPhysical
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

/-! Literal physical consumers: the actual raw clock, independent coefficient
ancilla and unrestricted spectator share the same one-qubit/CNOT program. -/

set_option autoImplicit false

open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

namespace QuantumAlgorithmResearchTests.DenseHistoryClockFiberRegression

example (n m d bits : ℕ) (hd : Odd d) (primitive : Bool) (s : ℕ) :
    let p := clockWeightProgram n m d bits primitive
    BlockEncoding
      (TensorGate (Matrix.diagonal (fun x : Reg n =>
        (thresholdWeight bits (rationalClockWeight n m d primitive x) : ℂ)))
        (1 : Matrix (Reg s) (Reg s) ℂ))
      (q1ComputedMeanPhysicalMatrix p s)
      (encodingFiber (ZeroStr (p.nodes+4*bits+1)))
      (encodingFiber (ZeroStr (p.nodes+4*bits+1))) 1 0 :=
  clock_weight_physical_blockEncoding n m d bits hd primitive s

-- A nonconstant primitive weight, with arbitrary physical spectator width.
example (s : ℕ) :
    let p := clockWeightProgram 3 2 3 7 true
    let gs := q1ComputedMeanPhysicalSteps p s
    reflectionLegal gs ∧ reflectionLegal (reflectionAdjoint gs) ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      QueryCount (reflectionCompile (reflectionAdjoint gs)) = 0 ∧
      GateCount (reflectionCompile gs) ≤ 60*p.nodes+16*7^2+30*7+1 ∧
      GateCount (reflectionCompile (reflectionAdjoint gs)) ≤ 60*p.nodes+16*7^2+30*7+1 := by
  dsimp only
  obtain ⟨hl,hli,_,hq,hg,hqa,hga,hb⟩ :=
    q1_computed_mean_physical_paid_resources (clockWeightProgram 3 2 3 7 true) s
  exact ⟨hl,hli,hq,hqa,hg.trans_le hb,hga.trans_le hb⟩

-- No zero/product-state premise is placed on the joint input to this Run.
example {n b : ℕ} (p : BooleanDAGWord n b) (s : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1ComputedMeanAuxWires p) × (Reg n × Reg s))) :
    Run 1 (relabelCircuit (q1ComputedMeanPhysicalToFiber p s)
      (reflectionCompile (q1ComputedMeanPhysicalSteps p s))) ψ =
      ApplyGate (q1ComputedMeanSpectatorMatrix p (Reg s)) ψ :=
  q1_computed_mean_physical_fiber_run p s ψ

example {n b : ℕ} (p : BooleanDAGWord n b) (s : ℕ) (x : Reg n) (y : Reg s) :
    (q1ComputedMeanPhysicalToFiber p s).symm (ZeroStr (p.nodes+4*b+1),(x,y)) =
      (regAppendEquiv (q1ComputedMeanWires p) s).symm (q1ComputedMeanInput p x,y) :=
  q1_computed_mean_physical_fiber_input p s x y

end QuantumAlgorithmResearchTests.DenseHistoryClockFiberRegression

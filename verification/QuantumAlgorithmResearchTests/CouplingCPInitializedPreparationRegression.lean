import QuantumAlgorithmResearch.CouplingCPCharacterization.InitializedPreparation
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict consumers of actual paid initialization and final physical error. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPInitializedPreparation
open QuantumAlgorithmResearch.CouplingCPCharacterization
open FixedAngle
open scoped Classical ComplexOrder

-- Literal emitter addresses, including empty and one-vertex words.
example : compilerVacuumWord 0 = [] := rfl
example : compilerVacuumWord 1 = [.x 1] := rfl
example : compilerVacuumWord 3 = [.x 1, .x 3, .x 5] := rfl
example : (compilerVacuumWord 129).length = 129 := compilerVacuumWord_length 129

example (n q degree : ℕ) :
    finiteWordLegal (compilerQubits n q degree) (compilerVacuumWord n) = true :=
  compilerVacuumWord_legal n q degree

-- No legal quantum input state is supplied as an assumption.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q degree : ℕ) :
    Run 1 (finiteCodeCircuit (compilerQubits n q degree) (compilerVacuumWord n))
      (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) =
      Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree (graphVacuum G).val (fun _ => false)) :=
  compilerVacuumWord_run G q degree

-- The unique prefix history carries n gates and leaves no measured record.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q degree : ℕ) :
    observedTraces 1
      (labelPrepend (compilerVacuumWord n) (.halt (I := Reg (compilerQubits n q degree)) true))
      (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) =
      [{ state := Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree (graphVacuum G).val (fun _ => false))
         accepted := true, queries := 0, gates := n, measurements := 0, outcomes := [] }] :=
  compilerVacuumWord_traces G q degree

-- Same physical program: literal initialized channel equals repeated map on
-- the actually produced vacuum density, not a separately supplied loader.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ) :
    (compilerInitializedChannel G q degree hn rows hrows hmem hdegree k m).map
      (labelPair (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))) =
    (compilerRepeatedChannel G q degree hn rows hrows hmem hdegree k m).map
      (augmentedGraphEncodedOperator G q degree
        (Matrix.single (graphVacuumInput G hn) (graphVacuumInput G hn) 1)) :=
  compilerInitializedChannel_zero_input G q degree hn rows hrows hmem hdegree k m

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ) :
    observedWellFormed (compilerInitializedProgram n q degree hn rows k m) :=
  compilerInitializedProgram_wellFormed G q degree hn rows hrows hmem hdegree k m

-- Full literal consumer: density/error/counts all refer to the same program.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) (K : ℕ) :
    let q := labelBits n
    let m := compilerMixingSteps n K
    let k := labelRetryCount m K
    let T := compilerInitializedChannel G q degree hn rows hrows hmem hdegree k m
    let Z := labelPair (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))
    IsDensityOperator (T.map Z) ∧
    Matrix.traceNorm (T.map Z - augmentedGraphEncodedOperator G q degree
      (General.sourceTarget (augmentedGraphStationaryLaw G hn))) / 2 ≤ (1 / 2 : ℝ) ^ K ∧
    ∀ ψ t, t ∈ observedTraces 1 (compilerInitializedProgram n q degree hn rows k m) ψ →
      t.queries = 0 ∧
      t.gates ≤ n + m * (1720 + q + (if n = 2 ^ q then q else
        k * (2 * q + labelComparatorCost (compilerLabelWire n q degree) n + 1))) ∧
      t.measurements ≤ m * (q + 3 + (if n = 2 ^ q then 0 else k * (q + 1))) :=
  compiler_initialized_preparation G degree hn rows hrows hmem hdegree hmax K

#print axioms compilerVacuumWord_run
#print axioms compilerVacuumWord_traces
#print axioms compilerInitializedProgram_wellFormed
#print axioms compilerInitializedChannel_zero_input
#print axioms compiler_initialized_paths
#print axioms compiler_initialized_preparation
end Tests.CouplingCPInitializedPreparation

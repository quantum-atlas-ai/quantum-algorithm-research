import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanRepeatFuel
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonConvergence
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Regression tests for repeat-counter fuel conservation and singleton convergence

Verifies concrete execution traces for `j = 0, 1, 3`, all theorem signatures
in `RegisteredScanRepeatFuel` and `GrandSingletonConvergence`, and standard
axiom closure.
-/

namespace Tests.CouplingCPRepeatFuel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open Matrix QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open General.RegisteredScanController
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

-- Concrete trace j = 0
private def trace0 : List (Option (Fin 2)) := [none, none]

example : stateRepeatFuel (initial 0 : State 2) = 0 := rfl
example : isPositiveRepeatState (initial 0 : State 2) = false := rfl
example : positiveRepeatSteps ([] : List FiniteGateCode) ([] : List (Fin 2)) []
    (initial 0) trace0 = 0 := rfl

private theorem exec0 :
    TraceExecution ([] : List FiniteGateCode) ([] : List (Fin 2)) []
      (initial 0) trace0 .finished :=
  .step none .silent rfl (.step none .finish rfl (.nil .finished))

example : positiveRepeatSteps ([] : List FiniteGateCode) ([] : List (Fin 2)) []
    (initial 0) trace0 = 0 :=
  positiveRepeatSteps_finished_eq [] ([] : List (Fin 2)) [] 0 exec0

-- Concrete trace j = 1 (with gate, measurement, feedback=1 reset X, and swap)
private def trace1 : List (Option (Fin 2)) :=
  [none, none, none, none, some 1, none, none, none, none, none, none, none]

example : stateRepeatFuel (initial 1 : State 2) = 1 := rfl
example : isPositiveRepeatState (initial 1 : State 2) = true := rfl
example : positiveRepeatSteps [.h 0] ([0] : List (Fin 2)) [.cx 0 1]
    (initial 1) trace1 = 1 := rfl

private theorem exec1 :
    TraceExecution [.h 0] ([0] : List (Fin 2)) [.cx 0 1]
      (initial 1) trace1 .finished :=
  .step none .silent rfl
    (.step none (.gate (.h 0)) rfl
      (.step none .silent rfl
        (.step none (.measure 0) rfl
          (.step (some 1) .silent rfl
            (.step none (.gate (.x 0)) rfl
              (.step none .silent rfl
                (.step none .silent rfl
                  (.step none (.gate (.cx 0 1)) rfl
                    (.step none .silent rfl
                      (.step none .silent rfl
                        (.step none .finish rfl (.nil .finished))))))))))))

example : positiveRepeatSteps [.h 0] ([0] : List (Fin 2)) [.cx 0 1]
    (initial 1) trace1 = 1 :=
  positiveRepeatSteps_finished_eq [.h 0] ([0] : List (Fin 2)) [.cx 0 1] 1 exec1

-- Concrete trace j = 3
private def trace3 : List (Option (Fin 2)) :=
  [none, none, none, none,
   none, none, none, none,
   none, none, none, none,
   none, none]

example : stateRepeatFuel (initial 3 : State 2) = 3 := rfl
example : isPositiveRepeatState (initial 3 : State 2) = true := rfl
example : positiveRepeatSteps ([] : List FiniteGateCode) ([] : List (Fin 2)) []
    (initial 3) trace3 = 3 := rfl

private theorem exec3 :
    TraceExecution ([] : List FiniteGateCode) ([] : List (Fin 2)) []
      (initial 3) trace3 .finished :=
  .step none .silent rfl
    (.step none .silent rfl
      (.step none .silent rfl
        (.step none .silent rfl
          (.step none .silent rfl
            (.step none .silent rfl
              (.step none .silent rfl
                (.step none .silent rfl
                  (.step none .silent rfl
                    (.step none .silent rfl
                      (.step none .silent rfl
                        (.step none .silent rfl
                          (.step none .silent rfl
                            (.step none .finish rfl (.nil .finished))))))))))))))

example : positiveRepeatSteps ([] : List FiniteGateCode) ([] : List (Fin 2)) []
    (initial 3) trace3 = 3 :=
  positiveRepeatSteps_finished_eq [] ([] : List (Fin 2)) [] 3 exec3

-- Signature checks for RegisteredScanRepeatFuel
example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {s next : State N} {feedback : Option (Fin 2)}
    {event : Event N} (h : advance W ws V s feedback = .ok (event, next)) :
    (if isPositiveRepeatState s then 1 else 0) + stateRepeatFuel next = stateRepeatFuel s :=
  advance_repeatFuel_step W ws V h

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {event : Event N} {next : State N}
    (h : advance W ws V (initial 0) none = .ok (event, next)) :
    isPositiveRepeatState (initial 0 : State N) = false ∧ stateRepeatFuel next = 0 :=
  advance_initial_zero W ws V h

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (k : ℕ) {event : Event N} {next : State N}
    (h : advance W ws V (initial (k + 1)) none = .ok (event, next)) :
    isPositiveRepeatState (initial (k + 1) : State N) = true ∧
      1 + stateRepeatFuel next = k + 1 :=
  advance_initial_succ W ws V k h

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ts : List (Task N)) {event : Event N} {next : State N}
    (h : advance W ws V (.running (.repeat 0 :: ts)) none = .ok (event, next)) :
    isPositiveRepeatState (.running (.repeat 0 :: ts) : State N) = false ∧
      stateRepeatFuel next = tasksRepeatFuel ts :=
  advance_repeat_zero W ws V ts h

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (k : ℕ) (ts : List (Task N)) {event : Event N} {next : State N}
    (h : advance W ws V (.running (.repeat (k + 1) :: ts)) none = .ok (event, next)) :
    isPositiveRepeatState (.running (.repeat (k + 1) :: ts) : State N) = true ∧
      1 + stateRepeatFuel next = (k + 1) + tasksRepeatFuel ts :=
  advance_repeat_succ W ws V k ts h

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {s final : State N} {trace : List (Option (Fin 2))}
    (h : TraceExecution W ws V s trace final) :
    positiveRepeatSteps W ws V s trace + stateRepeatFuel final = stateRepeatFuel s :=
  repeatFuel_conservation W ws V h

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) {final : State N} {trace : List (Option (Fin 2))}
    (h : TraceExecution W ws V (initial j) trace final) :
    positiveRepeatSteps W ws V (initial j) trace + stateRepeatFuel final = j ∧
      positiveRepeatSteps W ws V (initial j) trace ≤ j :=
  ⟨initial_repeatFuel_conservation W ws V j h, positiveRepeatSteps_le_initial W ws V j h⟩

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) {trace : List (Option (Fin 2))}
    (h : TraceExecution W ws V (initial j) trace .finished) :
    positiveRepeatSteps W ws V (initial j) trace = j :=
  positiveRepeatSteps_finished_eq W ws V j h

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {s final : State N} {trace : List (Option (Fin 2))}
    (h : TraceExecution W ws V s trace final) :
    positiveRepeatSteps W ws V s trace + nonPositiveRepeatSteps W ws V s trace =
      trace.length :=
  positiveRepeatSteps_add_nonPositiveRepeatSteps W ws V h

example {N : ℕ} (s : State N) :
    (RegisteredScanControllerStorage.stateCounters s).sum = stateRepeatFuel s :=
  stateCounters_sum_eq_stateRepeatFuel s

example {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) {s : State N}
    (hs : RegisteredScanControllerStorage.Shape W ws V j s) :
    stateRepeatFuel s ≤ j :=
  shape_stateRepeatFuel_le W ws V j hs

example : nonPositiveRepeatSteps ([] : List FiniteGateCode) ([] : List (Fin 2)) []
    (initial 0) trace0 = 2 := rfl

example : nonPositiveRepeatSteps [.h 0] ([0] : List (Fin 2)) [.cx 0 1]
    (initial 1) trace1 = 11 := rfl

example : nonPositiveRepeatSteps ([] : List FiniteGateCode) ([] : List (Fin 2)) []
    (initial 3) trace3 = 11 := rfl

-- Signature checks for GrandSingletonConvergence
example {m L : ℕ}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L) :
    GrandSingletonWord.repeatedWord image pre e 0 = [] ∧
      GrandSingletonWord.repeatedWord image pre e 2 =
        GrandSingletonWord.word image pre e ++ GrandSingletonWord.word image pre e :=
  ⟨rfl, by simp [GrandSingletonWord.repeatedWord]⟩

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L) (t : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ((GrandSingletonWord.stepMap image pre e : Operator (2^L) → Operator (2^L))^[t])
      (GrandSingletonWord.embed image pre e bg X) =
      GrandSingletonWord.embed image pre e bg
        (((weightedMap S π : Operator n → Operator n)^[t]) X) :=
  GrandSingletonWord.iterated_intertwine image pre e G P hMatch π bg t X

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L) (t : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    labelQuantumMap (GrandSingletonWord.repeatedProgram image pre e t)
      (GrandSingletonWord.embed image pre e bg X) =
      GrandSingletonWord.embed image pre e bg
        (((weightedMap S π : Operator n → Operator n)^[t]) X) :=
  GrandSingletonWord.repeatedProgram_intertwine image pre e G P hMatch π bg t X

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L) (t q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    ((fun Y => tensorLeft (GrandSingletonWord.stepMap image pre e) Y)^[t])
      (GrandSingletonWord.embedReference image pre e bg X) =
      GrandSingletonWord.embedReference image pre e bg
        (((fun Y => tensorLeft (weightedMap S π) Y)^[t]) X) :=
  GrandSingletonWord.iterated_raw_reference image pre e G P hMatch π bg t q X

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L) (t q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    tensorLeft (labelQuantumMap (GrandSingletonWord.repeatedProgram image pre e t))
      (GrandSingletonWord.embedReference image pre e bg X) =
      GrandSingletonWord.embedReference image pre e bg
        (((fun Y => tensorLeft (weightedMap S π) Y)^[t]) X) :=
  GrandSingletonWord.repeatedProgram_raw_reference image pre e G P hMatch π bg t q X

example {m L : ℕ}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (t : ℕ) :
    finiteWordLegal L (GrandSingletonWord.repeatedWord image pre e t) = true ∧
      QueryCount (finiteCodeCircuit L (GrandSingletonWord.repeatedWord image pre e t)) = 0 ∧
      GateCount (finiteCodeCircuit L (GrandSingletonWord.repeatedWord image pre e t)) =
        t * (GrandSingletonWord.word image pre e).length ∧
      (GrandSingletonWord.repeatedWord image pre e t).length ≤
        t * (30 * (pre.nodes + (GrandDAGScan.block image pre).nodes) + 5 * m) :=
  GrandSingletonWord.repeatedWord_resources image pre e t

example {m L : ℕ}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (t : ℕ) :
    ∀ ψ tr, tr ∈ observedTraces 1 (GrandSingletonWord.repeatedProgram image pre e t) ψ →
      tr.queries = 0 ∧
      tr.gates = t * (GrandSingletonWord.word image pre e).length ∧
      tr.gates ≤ t * (30 * (pre.nodes + (GrandDAGScan.block image pre).nodes) + 5 * m) ∧
      tr.measurements = 0 :=
  GrandSingletonWord.repeatedProgram_path_resources image pre e t

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L) (t : ℕ)
    (ρ : Operator n) (hρ : IsDensityOperator ρ)
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c * π.prob x)
    (hsurv : ∀ x y, SourcePair.survival S t x y ≤ u) :
    let Y := (GrandSingletonWord.repeatedChannel image pre e t).map
      (GrandSingletonWord.embed image pre e bg ρ)
    IsDensityOperator Y ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
        Real.sqrt (c * u) ∧
      observedWellFormed (GrandSingletonWord.repeatedProgram image pre e t) ∧
      ∀ ψ tr, tr ∈ observedTraces 1 (GrandSingletonWord.repeatedProgram image pre e t) ψ →
        tr.queries = 0 ∧
        tr.gates ≤ t * (30 * (pre.nodes + (GrandDAGScan.block image pre).nodes) + 5 * m) ∧
        tr.measurements = 0 :=
  GrandSingletonWord.singleton_density_convergence image pre e G P hMatch π bg t ρ hρ
    c u hc hmass hsurv

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L) (hn : n ≤ 1) (t : ℕ)
    (ρ : Operator n) (hρ : IsDensityOperator ρ) :
    let Y := (GrandSingletonWord.repeatedChannel image pre e t).map
      (GrandSingletonWord.embed image pre e bg ρ)
    IsDensityOperator Y ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) = 0 :=
  GrandSingletonWord.singleton_one_density_exact image pre e G P hMatch π bg hn t ρ hρ

#print axioms repeatFuel_conservation
#print axioms initial_repeatFuel_conservation
#print axioms positiveRepeatSteps_finished_eq
#print axioms positiveRepeatSteps_add_nonPositiveRepeatSteps
#print axioms stateCounters_sum_eq_stateRepeatFuel
#print axioms shape_stateRepeatFuel_le
#print axioms GrandSingletonWord.iterated_intertwine
#print axioms GrandSingletonWord.repeatedProgram_intertwine
#print axioms GrandSingletonWord.iterated_raw_reference
#print axioms GrandSingletonWord.repeatedProgram_raw_reference
#print axioms GrandSingletonWord.repeatedProgram_path_resources
#print axioms GrandSingletonWord.singleton_density_convergence
#print axioms GrandSingletonWord.singleton_one_density_exact

end Tests.CouplingCPRepeatFuel

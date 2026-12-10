import QuantumAlgorithmResearch.CouplingCPCharacterization.ControllerExecution
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Strict full-type consumers and literal boundary executions of the actual
data-driven quantum-action port. No raw fee or Python-codec claim is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace Tests.CouplingCPController
open QuantumAlgorithmResearch.CouplingCPCharacterization FixedAngle
open FixedAngle.ControllerExecution
open scoped Classical ComplexOrder

example (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n)) (k m : ℕ) :
    compilerRepeatedProgram n q degree hn rows k (m + 1) =
      continueObserved (compilerRepeatedProgram n q degree hn rows k m)
        (fun _ => compilerGraphStepProgram n q degree hn rows k) :=
  compilerRepeatedProgram_succ_continue n q degree hn rows k m

example (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n)) (k m : ℕ) :
    denote n q degree hn rows k (initialTasks n q degree m) =
      continueObserved (compilerInitializedProgram n q degree hn rows k m) (fun _ => .halt true) :=
  initialTasks_actual n q degree hn rows k m

example (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n)) (k : ℕ)
    (tasks : List (Task (compilerQubits n q degree))) :
    tickDenote n q degree hn rows k (tick n q degree hn rows k tasks) =
      denote n q degree hn rows k tasks := tick_correct n q degree hn rows k tasks

example (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n)) (k : ℕ)
    (tasks : List (Task (compilerQubits n q degree))) :
    ∃ event, next n q degree hn rows k tasks = some event ∧
      (∀ tail, event ≠ .silent tail) ∧
      tickDenote n q degree hn rows k event = denote n q degree hn rows k tasks :=
  next_correct n q degree hn rows k tasks

example (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n)) (k : ℕ)
    (w : Fin (compilerQubits n q degree)) (p : Pending (compilerQubits n q degree))
    (tasks : List (Task (compilerQubits n q degree))) (b : Fin 2) :
    ∃ response, request n q degree hn rows k (.pending w p tasks) (some b) = .ok response ∧
      ResponseDenotes n q degree hn rows k
        (denote n q degree hn rows k (supply n q degree p b tasks)) response :=
  request_pending n q degree hn rows k w p tasks b

example (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n)) (k m : ℕ) :
    ∃ response, request n q degree hn rows k (.running (initialTasks n q degree m)) none =
      .ok response ∧ ResponseDenotes n q degree hn rows k
        (continueObserved (compilerInitializedProgram n q degree hn rows k m)
          (fun _ => .halt true)) response := initial_request n q degree hn rows k m

example (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n)) (k m : ℕ)
    (O : Operator (2 ^ compilerQubits n q degree)) :
    observedKrausLeaves O (relabelObserved (bitVecEquiv _)
      (denote n q degree hn rows k (initialTasks n q degree m))) =
    (observedKrausLeaves O (relabelObserved (bitVecEquiv _)
      (compilerInitializedProgram n q degree hn rows k m))).map
        (fun leaf => { leaf with accepted := true }) :=
  initialTasks_raw_leaves n q degree hn rows k m O

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ)
    (A : Operator (2 ^ compilerQubits n q degree)) :
    labelQuantumMap (denote n q degree hn rows k (initialTasks n q degree m)) A =
      (compilerInitializedChannel G q degree hn rows hrows hmem hdegree k m).map A :=
  initialTasks_channel_map G q degree hn rows hrows hmem hdegree k m A

-- The new task output feeds the original physical qsample guarantee on zero.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) (K : ℕ) :
    let q := labelBits n
    let m := compilerMixingSteps n K
    let k := labelRetryCount m K
    let M := labelQuantumMap (denote n q degree hn rows k (initialTasks n q degree m))
    let Z := labelPair (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))
    IsDensityOperator (M Z) ∧ Matrix.traceNorm (M Z - augmentedGraphEncodedOperator G q degree
      (General.sourceTarget (augmentedGraphStationaryLaw G hn))) / 2 ≤ (1 / 2 : ℝ) ^ K := by
  dsimp only
  rw [initialTasks_channel_map G _ degree hn rows hrows hmem hdegree]
  exact (compiler_initialized_preparation G degree hn rows hrows hmem hdegree hmax K).imp_right
    (fun h => h.1)

example (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n)) (k fuel : ℕ)
    (tasks : List (Task (compilerQubits n q degree))) (event : Tick (compilerQubits n q degree))
    (ht : ∀ task ∈ tasks, GoodTask n q degree task)
    (hr : resume n q degree hn rows k fuel tasks = some event) : GoodTick n q degree event :=
  resume_good n q degree hn rows k fuel tasks event ht hr

-- Literal kernel runs, including the paid prefix when there is no outer loop.
example : request 1 0 0 (by decide) (fun _ => []) 0
    (.running (initialTasks 1 0 0 0)) none =
      .ok (.gate (.x 1), .running [.word [], .outer 0]) := rfl

example : request 1 0 0 (by decide) (fun _ => []) 0
    (.running [.word [], .outer 0]) none = .ok (.finish, .finished) := by
  simp [request, next, controlRank, taskWeight, resume, tick]
  rfl

-- n=1,q=0 is full threshold; k=0 still follows its fair-word branch.
example : tick 1 0 0 (by decide) (fun _ => []) 0 [.fresh] = .silent [.word []] := rfl
example : tick 4 2 0 (by decide) (fun _ => []) 0 [.fresh] =
    .silent [.word [.h (compilerLabelWire 4 2 0 0).val,
      .h (compilerLabelWire 4 2 0 1).val]] := rfl

-- Non-full threshold k=0 finishes retry but retains the outer continuation.
example : tick 3 2 0 (by decide) (fun _ => []) 0 [.fresh, .outer 1] =
    .silent [.retry 0 false, .outer 1] := rfl

example : next 3 2 0 (by decide) (fun _ => []) 0 [.retry 0 false, .outer 1] =
    some (.measure (compilerLabelWire 3 2 0 0)
      (.read [compilerLabelWire 3 2 0 1] []) [.outer 0]) := rfl

-- The two ACTUAL flag outcomes do different paid work; neither aborts outer.
example : supply 3 2 0 (.accepted 0) 0 [.outer 1] =
    [.erase [compilerLabelWire 3 2 0 0, compilerLabelWire 3 2 0 1], .retry 0 false, .outer 1] := rfl
example : supply 3 2 0 (.accepted 4) 1 [.outer 1] =
    [.word [.x (compilerFlag 3 2 0).val], .retry 4 true, .outer 1] := rfl
example : request 3 2 0 (by decide) (fun _ => []) 1
    (.pending (compilerFlag 3 2 0) (.accepted 4) [.outer 1]) (some 1) =
    .ok (.gate (.x (compilerFlag 3 2 0).val), .running [.word [], .retry 4 true, .outer 1]) := rfl
example : request 3 2 0 (by decide) (fun _ => []) 1
    (.pending (compilerFlag 3 2 0) (.accepted 0) [.outer 1]) (some 0) =
    .ok (.measure (compilerLabelWire 3 2 0 0), .pending (compilerLabelWire 3 2 0 0)
      (.reset (compilerLabelWire 3 2 0 0)) [.erase [compilerLabelWire 3 2 0 1], .retry 0 false, .outer 1]) := rfl
example : next 3 2 0 (by decide) (fun _ => []) 1 [.retry 4 true, .outer 1] =
    some (.measure (compilerLabelWire 3 2 0 0)
      (.read [compilerLabelWire 3 2 0 1] []) [.outer 0]) := rfl

example : supply 3 2 0 (.read [compilerLabelWire 3 2 0 1] []) 1 [] =
    [.read [compilerLabelWire 3 2 0 1] [1]] := rfl
example : supply 3 2 0 (.read [] [1]) 0 [] = [.read [] [1, 0]] := rfl
example : oldLabelSelect 3 (by decide) [1, 1] = ⟨0, by decide⟩ := rfl
example : oldLabelSelect 3 (by decide) [1, 0] = ⟨1, by decide⟩ := rfl

example : request 1 0 0 (by decide) (fun _ => []) 0
    (.pending (compilerFlag 1 0 0) (.accepted 0) []) none = .error .missingFeedback := rfl
example : request 1 0 0 (by decide) (fun _ => []) 0
    (.running []) (some 0) = .error .unsolicitedFeedback := rfl
example : request 1 0 0 (by decide) (fun _ => []) 0
    .finished (some 1) = .error .unsolicitedFeedback := rfl
example : request 1 0 0 (by decide) (fun _ => []) 0
    .finished none = .ok (.finish, .finished) := rfl

#print axioms initialTasks_actual
#print axioms tick_correct
#print axioms next_correct
#print axioms request_running
#print axioms request_pending
#print axioms initialTasks_raw_leaves
#print axioms initialTasks_channel_map
#print axioms tick_good
#print axioms supply_good
#print axioms resume_good
end Tests.CouplingCPController

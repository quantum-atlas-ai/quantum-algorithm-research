import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanReturned
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-!
# A finite-data controller for the actual repeated scan source program

Only words, wire lists and a repetition counter occur in runtime tasks.
Observed trees and ranks occur in proofs, not in `tick` or `advance`.
The abstract transition budget counts gate requests, measurements, feedback
transactions and silent transitions; it is not a raw bit-machine clock.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanController
set_option autoImplicit false
set_option maxHeartbeats 500000
open FixedAngle FixedWord GrandDAGScan RegisteredScanMass RegisteredScanCleanupLayout
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical

inductive Task (N : ℕ) where
  | word : List FiniteGateCode → Task N
  | erase : List (Fin N) → Task N
  | repeat : ℕ → Task N

inductive Tick (N : ℕ) where
  | silent : List (Task N) → Tick N
  | gate : FiniteGateCode → List (Task N) → Tick N
  | measure : Fin N → List (Task N) → Tick N
  | finish : Tick N

inductive State (N : ℕ) where
  | running : List (Task N) → State N
  | pending : Fin N → List (Task N) → State N
  | finished : State N

inductive Event (N : ℕ) where
  | silent : Event N
  | gate : FiniteGateCode → Event N
  | measure : Fin N → Event N
  | finish : Event N

inductive ProtocolError where
  | missingFeedback
  | unsolicitedFeedback
  | alreadyFinished
  deriving DecidableEq

variable {N : ℕ}

/-- Both supplied outcomes are retained. A one is followed by an actual X. -/
def supply (w : Fin N) (o : Fin 2) (tail : List (Task N)) : List (Task N) :=
  if o = 0 then tail else .word [.x w.val] :: tail

/-- One transition, with no rank computation or expansion into quantum trees. -/
def tick (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) : List (Task N) → Tick N
  | [] => .finish
  | .word [] :: tail => .silent tail
  | .word (g :: gs) :: tail => .gate g (.word gs :: tail)
  | .erase [] :: tail => .silent tail
  | .erase (w :: rest) :: tail => .measure w (.erase rest :: tail)
  | .repeat 0 :: tail => .silent tail
  | .repeat (j+1) :: tail =>
      .silent (.word word :: .erase ws :: .word swap :: .repeat j :: tail)

def tickResult : Tick N → Event N × State N
  | .silent tail => (.silent, .running tail)
  | .gate g tail => (.gate g, .running tail)
  | .measure w tail => (.measure w, .pending w tail)
  | .finish => (.finish, .finished)

/-- The next measurement bit must be supplied before any further action.
Feedback on a running or finished state is rejected, not silently ignored. -/
def advance (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) (state : State N) (feedback : Option (Fin 2)) :
    Except ProtocolError (Event N × State N) :=
  match state, feedback with
  | .running tasks, none => .ok (tickResult (tick word ws swap tasks))
  | .running _, some _ => .error .unsolicitedFeedback
  | .pending _ _, none => .error .missingFeedback
  | .pending w tail, some o => .ok (.silent, .running (supply w o tail))
  | .finished, _ => .error .alreadyFinished

def initial (j : ℕ) : State N := .running [.repeat j]

/-- The counter is expanded only in the proof denotation. -/
noncomputable def repeatFollow (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) : ℕ → ObservedCircuit (Reg N) → ObservedCircuit (Reg N)
  | 0, next => next
  | j+1, next => labelPrepend word (labelErase ws (labelPrepend swap
      (repeatFollow word ws swap j next)))

noncomputable def taskDenote (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) (task : Task N)
    (next : ObservedCircuit (Reg N)) : ObservedCircuit (Reg N) :=
  match task with
  | .word w => labelPrepend w next
  | .erase wires => labelErase wires next
  | .repeat j => repeatFollow word ws swap j next

noncomputable def denote (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) (tasks : List (Task N)) : ObservedCircuit (Reg N) :=
  tasks.foldr (taskDenote word ws swap) (.halt false)

theorem supply_correct (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) (w : Fin N) (o : Fin 2) (tail : List (Task N)) :
    denote word ws swap (supply w o tail) =
      labelResetMeasured w o (denote word ws swap tail) := by
  by_cases ho : o = 0 <;> simp [supply,ho,denote,taskDenote,labelResetMeasured]

noncomputable def tickDenote (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) : Tick N → ObservedCircuit (Reg N)
  | .silent tail => denote word ws swap tail
  | .gate g tail => labelPrepend [g] (denote word ws swap tail)
  | .measure w tail => .measure 2 (labelReadWire w)
      (fun o => denote word ws swap (supply w o tail))
  | .finish => .halt false

/-- Exact local semantics for all data and both measurement branches. -/
theorem tick_correct (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) (tasks : List (Task N)) :
    tickDenote word ws swap (tick word ws swap tasks) = denote word ws swap tasks := by
  cases tasks with
  | nil => rfl
  | cons task tail =>
    cases task with
    | word w => cases w <;> rfl
    | erase wires =>
      cases wires with
      | nil => rfl
      | cons w rest =>
        change Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit.measure 2 _ _ = _
        congr 1
        funext o
        exact supply_correct word ws swap w o _
    | «repeat» j => cases j <;> rfl

noncomputable def stateDenote (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) : State N → ObservedCircuit (Reg N)
  | .running tasks => denote word ws swap tasks
  | .pending w tail => .measure 2 (labelReadWire w)
      (fun o => denote word ws swap (supply w o tail))
  | .finished => .halt false

/-- At a pause the caller supplies the one current measured outcome.
The returned continuation is the corresponding branch, with paid reset X. -/
theorem pending_branch (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) (w : Fin N) (tail : List (Task N)) (o : Fin 2) :
    stateDenote word ws swap (.running (supply w o tail)) =
      labelResetMeasured w o (denote word ws swap tail) :=
  supply_correct word ws swap w o tail

/-- The exact actual source program, including terminal false and all resets. -/
theorem initial_actual {m c p R J : ℕ}
    (g : GrandDAGBlock m (Fin (slots p*c)))
    (image : GrandDAGBlock (m+R) (Fin m)) (pre : Preimage m R J)
    (b : ℕ) (hb : 0 < b) (hcap : R+J=p+1) (j : ℕ) :
    stateDenote (RegisteredScanPartialCleanup.word g image pre b hb hcap)
      (GrandObserved.seedWires (wires g b hb hcap pre.nodes (block image pre).nodes))
      (GrandReturned.swapWord (wires g b hb hcap pre.nodes (block image pre).nodes))
      (initial j) = RegisteredScanReturned.repeatedProgram g image pre b hb hcap j := by
  change repeatFollow _ _ _ j (.halt false) = _
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [repeatFollow,RegisteredScanReturned.repeatedProgram,ih]

/-- A task rank paying a combined measurement/feedback transition. -/
def taskWeight (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) : Task N → ℕ
  | .word w => w.length+1
  | .erase wires => 3*wires.length+1
  | .repeat j => j*(word.length+swap.length+3*ws.length+4)+1

def rank (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) (tasks : List (Task N)) : ℕ :=
  (tasks.map (taskWeight word ws swap)).sum

/-- Measurement plus the supply of either actual bit decreases task rank. -/
theorem measurement_rank (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) (w : Fin N) (rest : List (Fin N))
    (tail : List (Task N)) (o : Fin 2) :
    rank word ws swap (supply w o (.erase rest :: tail)) <
      rank word ws swap (.erase (w :: rest) :: tail) := by
  by_cases ho : o = 0
  · simp [supply,ho,rank,taskWeight]
  · simp [supply,ho,rank,taskWeight]
    omega

/-- Abstract execution work: unlike task rank, this also pays the separate
feedback transaction. It is not evaluated by the runtime controller. -/
def taskBudget (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) : Task N → ℕ
  | .word w => w.length+1
  | .erase wires => 4*wires.length+1
  | .repeat j => j*(word.length+swap.length+4*ws.length+4)+1

def budget (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) (tasks : List (Task N)) : ℕ :=
  (tasks.map (taskBudget word ws swap)).sum

def stateBudget (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) : State N → ℕ
  | .running tasks => budget word ws swap tasks+1
  | .pending _ tail => budget word ws swap tail+4
  | .finished => 0

private theorem tick_budget (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) (tasks : List (Task N)) :
    stateBudget word ws swap (tickResult (tick word ws swap tasks)).2 <
      stateBudget word ws swap (.running tasks) := by
  cases tasks with
  | nil => simp [tick,tickResult,stateBudget,budget]
  | cons task tail =>
    cases task with
    | word w => cases w <;> simp [tick,tickResult,stateBudget,budget,taskBudget]
    | erase wires =>
      cases wires <;> simp [tick,tickResult,stateBudget,budget,taskBudget]
      omega
    | «repeat» j =>
      cases j <;> simp [tick,tickResult,stateBudget,budget,taskBudget,Nat.succ_mul]
      omega

/-- Every accepted protocol transaction strictly spends the abstract budget.
This includes silent transitions and both possible measurement outcomes. -/
theorem advance_budget (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) (s t : State N) (feedback : Option (Fin 2))
    (event : Event N) (h : advance word ws swap s feedback = .ok (event,t)) :
    stateBudget word ws swap t < stateBudget word ws swap s := by
  cases s with
  | finished => cases feedback <;> simp [advance] at h
  | pending w tail =>
    cases feedback with
    | none => simp [advance] at h
    | some o =>
      simp only [advance,Except.ok.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      by_cases ho : o = 0 <;> simp [stateBudget,supply,ho,budget,taskBudget]
      omega
  | running tasks =>
    cases feedback with
    | some o => simp [advance] at h
    | none =>
      have he : tickResult (tick word ws swap tasks) = (event,t) := Except.ok.inj h
      have ht := congrArg Prod.snd he
      change (tickResult (tick word ws swap tasks)).2 = t at ht
      rw [← ht]
      exact tick_budget word ws swap tasks

/-- A concrete sequence of accepted calls; no denotation or correctness
certificate is supplied by its constructors. -/
inductive Execution (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) : ℕ → State N → State N → Prop where
  | nil (s : State N) : Execution word ws swap 0 s s
  | step {k : ℕ} {s t u : State N} (feedback : Option (Fin 2)) (event : Event N)
      (h : advance word ws swap s feedback = .ok (event,t))
      (rest : Execution word ws swap k t u) : Execution word ws swap (k+1) s u

theorem execution_budget (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) {k : ℕ} {s t : State N}
    (h : Execution word ws swap k s t) :
    k+stateBudget word ws swap t ≤ stateBudget word ws swap s := by
  induction h with
  | nil s => omega
  | step feedback event h rest ih =>
    have hd := advance_budget word ws swap _ _ feedback event h
    omega

/-- Uniform all-outcome call bound, including the final halt call. -/
theorem initial_execution_budget (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) (j : ℕ) {k : ℕ} {t : State N}
    (h : Execution word ws swap k (initial j) t) :
    k ≤ j*(word.length+swap.length+4*ws.length+4)+2 := by
  have hb := execution_budget word ws swap h
  simp only [initial,stateBudget,budget,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,taskBudget,Nat.add_zero] at hb
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanController

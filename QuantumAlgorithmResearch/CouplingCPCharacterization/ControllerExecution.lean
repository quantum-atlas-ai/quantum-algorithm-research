import QuantumAlgorithmResearch.CouplingCPCharacterization.InitializedPreparation
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # A data-driven quantum-action consumer for the compact CP preparation

Runtime tasks below contain finite gate codes, wires, saved bits and counters.
Observed trees occur only in the proof denotation. This layer does not claim
the Python PC/body-table/statistics codec or a raw-machine cost bound.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.ControllerExecution
set_option autoImplicit false
set_option maxHeartbeats 2000000
open FixedWord ContextualSource
open scoped BigOperators Classical

private def follow {I : Type} (p next : ObservedCircuit I) : ObservedCircuit I :=
  continueObserved p (fun _ => next)

private theorem follow_assoc {I : Type} (p r s : ObservedCircuit I) :
    follow (follow p r) s = follow p (follow r s) := by
  induction p with
  | halt b => rfl
  | step g p ih => simp only [follow, continueObserved] at ih ⊢; rw [ih]
  | measure a label p ih =>
    simp only [follow, continueObserved] at ih ⊢
    congr 1
    funext o
    exact ih o
  | project P p r ihp ihr =>
    simp only [follow, continueObserved] at ihp ihr ⊢
    rw [ihp, ihr]

private theorem follow_prepend {N : ℕ} (word : List FiniteGateCode)
    (p next : ObservedCircuit (Reg N)) :
    follow (labelPrepend word p) next = labelPrepend word (follow p next) := by
  induction word with
  | nil => rfl
  | cons g gs ih =>
    change Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit.step _ (follow (labelPrepend gs p) next) = _
    rw [ih]
    rfl

private theorem follow_reset {N : ℕ} (w : Fin N) (o : Fin 2)
    (p next : ObservedCircuit (Reg N)) :
    follow (labelResetMeasured w o p) next = labelResetMeasured w o (follow p next) := by
  by_cases h : o = 0 <;> simp only [labelResetMeasured, h, if_true, if_false, follow_prepend]

private theorem follow_erase {N : ℕ} (ws : List (Fin N))
    (p next : ObservedCircuit (Reg N)) :
    follow (labelErase ws p) next = labelErase ws (follow p next) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [labelErase, follow, continueObserved]
    congr 1
    funext o
    change follow (labelResetMeasured w o (labelErase ws p)) next = _
    rw [follow_reset, ih]
    rfl

private theorem follow_oldReset {N : ℕ} (ws : List (Fin N)) (history : List (Fin 2))
    (p next : ObservedCircuit (Reg N)) :
    follow (oldLabelReset ws history p) next = oldLabelReset ws history (follow p next) := by
  induction ws generalizing history with
  | nil => rfl
  | cons w ws ih =>
    cases history with
    | nil => rfl
    | cons o history => simp only [oldLabelReset, follow_reset, ih]

private theorem follow_observe {N : ℕ} (ws : List (Fin N))
    (p : List (Fin 2) → ObservedCircuit (Reg N)) (next : ObservedCircuit (Reg N)) :
    follow (oldLabelObserve ws p) next = oldLabelObserve ws (fun h => follow (p h) next) := by
  induction ws generalizing p with
  | nil => rfl
  | cons w ws ih =>
    simp only [oldLabelObserve, follow, continueObserved]
    congr 1
    funext o
    exact ih _

/-- The same retry, with explicit success guards and a final continuation.
Guards after success have no quantum action; no classical cost is removed. -/
noncomputable def retryFollow {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n : ℕ) : ℕ → Bool →
    ObservedCircuit (Reg N) → ObservedCircuit (Reg N)
  | 0, _, next => next
  | r + 1, true, next => retryFollow label flag work n r true next
  | r + 1, false, next =>
      labelPrepend (labelFairWord label ++ labelComparator label flag work n)
        (.measure 2 (labelReadWire flag) (fun o =>
          if o = 0 then labelErase ((List.finRange q).map label)
            (retryFollow label flag work n r false next)
          else labelResetMeasured flag o (retryFollow label flag work n r true next)))

private theorem retryFollow_success {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n r : ℕ) (next : ObservedCircuit (Reg N)) :
    retryFollow label flag work n r true next = next := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

private theorem retryFollow_actual {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n r : ℕ) (next : ObservedCircuit (Reg N)) :
    follow (labelRetryCore label flag work n r) next =
      retryFollow label flag work n r false next := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [labelRetryCore, follow_prepend]
    congr 1
    change Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit.measure 2 _ _ = _
    congr 1
    funext o
    by_cases h : o = 0
    · simp only [h, if_true]
      change follow (labelErase _ (labelRetryCore label flag work n r)) next = _
      rw [follow_erase, ih]
    · simp only [h, if_false]
      change follow (labelResetMeasured flag o (.halt true)) next = _
      rw [follow_reset, retryFollow_success]
      rfl

/-- The full-threshold branch is present even for zero retry count. -/
noncomputable def freshFollow {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n k : ℕ) (next : ObservedCircuit (Reg N)) :
    ObservedCircuit (Reg N) :=
  if n = 2 ^ q then labelPrepend (labelFairWord label) next
  else retryFollow label flag work n k false next

private theorem freshFollow_actual {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (work : List (Fin N)) (n k : ℕ) (next : ObservedCircuit (Reg N)) :
    follow (labelRetryProgram label flag work n k) next = freshFollow label flag work n k next := by
  by_cases h : n = 2 ^ q
  · simp only [labelRetryProgram, freshFollow, h, if_true, follow_prepend]
    rfl
  · simp only [labelRetryProgram, freshFollow, h, if_false, retryFollow_actual]

/-- One step in the emitter order, with the saved old-label record. -/
noncomputable def stepFollow (n q degree : ℕ) (hn : 0 < n)
    (rows : Fin n → List (Fin n)) (k : ℕ)
    (next : ObservedCircuit (Reg (compilerQubits n q degree))) :
    ObservedCircuit (Reg (compilerQubits n q degree)) :=
  oldLabelObserve (compilerOldLabelWires n q degree) (fun history =>
    let site := oldLabelSelect n hn history
    compilerSiteContinue n q degree site (rows site)
      (oldLabelReset (compilerOldLabelWires n q degree) history
        (freshFollow (compilerLabelWire n q degree) (compilerFlag n q degree)
          (compilerWork n q degree) n k next)))

private theorem stepFollow_actual (n q degree : ℕ) (hn : 0 < n)
    (rows : Fin n → List (Fin n)) (k : ℕ)
    (next : ObservedCircuit (Reg (compilerQubits n q degree))) :
    follow (compilerGraphStepProgram n q degree hn rows k) next =
      stepFollow n q degree hn rows k next := by
  rw [compilerGraphStepProgram, follow_observe]
  congr 1
  funext history
  simp only [compilerSiteContinue, follow_prepend, follow_erase, follow_oldReset,
    freshFollow_actual]

/-- Stored as a counter in the task machine, expanded only in this denotation. -/
noncomputable def repeatFollow (n q degree : ℕ) (hn : 0 < n)
    (rows : Fin n → List (Fin n)) (k : ℕ) : ℕ →
    ObservedCircuit (Reg (compilerQubits n q degree)) →
    ObservedCircuit (Reg (compilerQubits n q degree))
  | 0, next => next
  | m + 1, next => repeatFollow n q degree hn rows k m (stepFollow n q degree hn rows k next)

private theorem repeatFollow_front (n q degree : ℕ) (hn : 0 < n)
    (rows : Fin n → List (Fin n)) (k m : ℕ)
    (next : ObservedCircuit (Reg (compilerQubits n q degree))) :
    repeatFollow n q degree hn rows k (m + 1) next =
      stepFollow n q degree hn rows k (repeatFollow n q degree hn rows k m next) := by
  induction m generalizing next with
  | zero => rfl
  | succ m ih => exact ih _

private theorem repeatFollow_actual (n q degree : ℕ) (hn : 0 < n)
    (rows : Fin n → List (Fin n)) (k m : ℕ)
    (next : ObservedCircuit (Reg (compilerQubits n q degree))) :
    follow (compilerRepeatedProgram n q degree hn rows k m) next =
      repeatFollow n q degree hn rows k m next := by
  induction m generalizing next with
  | zero => rfl
  | succ m ih =>
    rw [compilerRepeatedProgram_succ_continue]
    change follow (follow (compilerRepeatedProgram n q degree hn rows k m)
      (compilerGraphStepProgram n q degree hn rows k)) next = _
    rw [follow_assoc, stepFollow_actual, ih]
    rfl

/-- CP-specific runtime data. There is no observed tree or feedback function
in a task. Saved old bits are in their measured, low-first order. -/
inductive Task (N : ℕ) where
  | word : List FiniteGateCode → Task N
  | erase : List (Fin N) → Task N
  | reset : List (Fin N) → List (Fin 2) → Task N
  | read : List (Fin N) → List (Fin 2) → Task N
  | fresh : Task N
  | retry : ℕ → Bool → Task N
  | flag : ℕ → Task N
  | outer : ℕ → Task N

/-- The action to perform with the one current measurement bit. -/
inductive Pending (N : ℕ) where
  | reset : Fin N → Pending N
  | read : List (Fin N) → List (Fin 2) → Pending N
  | accepted : ℕ → Pending N

inductive Tick (N : ℕ) where
  | silent : List (Task N) → Tick N
  | gate : FiniteGateCode → List (Task N) → Tick N
  | measure : Fin N → Pending N → List (Task N) → Tick N
  | finish : Tick N

/-- The port protocol makes the outstanding measurement explicit. A gate
reply is executed by the caller before the next no-feedback request. -/
inductive State (N : ℕ) where
  | running : List (Task N) → State N
  | pending : Fin N → Pending N → List (Task N) → State N
  | finished : State N

inductive Command (N : ℕ) where
  | gate : FiniteGateCode → Command N
  | measure : Fin N → Command N
  | finish : Command N

inductive ProtocolError where
  | missingFeedback
  | unsolicitedFeedback
  | internalExhaustion
  deriving DecidableEq

section Data
variable (n q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n)) (k : ℕ)
local notation "N" => compilerQubits n q degree

/-- Supply exactly one binary outcome, without sampling or postselection. -/
def supply (p : Pending N) (b : Fin 2) (tail : List (Task N)) : List (Task N) :=
  match p with
  | .reset w => if b = 0 then tail else .word [.x w.val] :: tail
  | .read ws history => .read ws (history ++ [b]) :: tail
  | .accepted r =>
      if b = 0 then .erase (compilerOldLabelWires n q degree) :: .retry r false :: tail
      else .word [.x (compilerFlag n q degree).val] :: .retry r true :: tail

/-- One actual control transition; a gate/measurement stops the transaction. -/
def tick : List (Task N) → Tick N
  | [] => .finish
  | .word [] :: tail => .silent tail
  | .word (g :: gs) :: tail => .gate g (.word gs :: tail)
  | .erase [] :: tail => .silent tail
  | .erase (w :: ws) :: tail => .measure w (.reset w) (.erase ws :: tail)
  | .reset (w :: ws) (o :: history) :: tail =>
      .silent (if o = 0 then .reset ws history :: tail
        else .word [.x w.val] :: .reset ws history :: tail)
  | .reset _ _ :: tail => .silent tail
  | .read [] history :: tail =>
      let site := oldLabelSelect n hn history
      .silent (.word (compilerSiteWord n q degree site (rows site)) ::
        .erase (siteEnvironment (siteWire n q degree site)) ::
        .reset (compilerOldLabelWires n q degree) history :: .fresh :: tail)
  | .read (w :: ws) history :: tail => .measure w (.read ws history) tail
  | .fresh :: tail =>
      .silent (if n = 2 ^ q then .word (labelFairWord (compilerLabelWire n q degree)) :: tail
        else .retry k false :: tail)
  | .retry 0 _ :: tail => .silent tail
  | .retry (r + 1) true :: tail => .silent (.retry r true :: tail)
  | .retry (r + 1) false :: tail =>
      .silent (.word (labelFairWord (compilerLabelWire n q degree) ++
        labelComparator (compilerLabelWire n q degree) (compilerFlag n q degree)
          (compilerWork n q degree) n) :: .flag r :: tail)
  | .flag r :: tail => .measure (compilerFlag n q degree) (.accepted r) tail
  | .outer 0 :: tail => .silent tail
  | .outer (m + 1) :: tail =>
      .silent (.read (compilerOldLabelWires n q degree) [] :: .outer m :: tail)

/-- The caller starts on the standard zero register and receives the paid X
prefix before any old-label measurement, even when m is zero. -/
def initialTasks (m : ℕ) : List (Task N) := [.word (compilerVacuumWord n), .outer m]

/-- Proof-only meaning of one task, with the actual remaining continuation. -/
noncomputable def taskDenote (task : Task N) (next : ObservedCircuit (Reg N)) :
    ObservedCircuit (Reg N) :=
  match task with
  | .word word => labelPrepend word next
  | .erase ws => labelErase ws next
  | .reset ws history => oldLabelReset ws history next
  | .read ws saved => oldLabelObserve ws (fun suffix =>
      let history := saved ++ suffix
      let site := oldLabelSelect n hn history
      compilerSiteContinue n q degree site (rows site)
        (oldLabelReset (compilerOldLabelWires n q degree) history
          (freshFollow (compilerLabelWire n q degree) (compilerFlag n q degree)
            (compilerWork n q degree) n k next)))
  | .fresh => freshFollow (compilerLabelWire n q degree) (compilerFlag n q degree)
      (compilerWork n q degree) n k next
  | .retry r success => retryFollow (compilerLabelWire n q degree) (compilerFlag n q degree)
      (compilerWork n q degree) n r success next
  | .flag r => .measure 2 (labelReadWire (compilerFlag n q degree)) (fun o =>
      if o = 0 then labelErase (compilerOldLabelWires n q degree)
        (retryFollow (compilerLabelWire n q degree) (compilerFlag n q degree)
          (compilerWork n q degree) n r false next)
      else labelResetMeasured (compilerFlag n q degree) o
        (retryFollow (compilerLabelWire n q degree) (compilerFlag n q degree)
          (compilerWork n q degree) n r true next))
  | .outer m => repeatFollow n q degree hn rows k m next

/-- Expanded only for the correctness proof, never held by the controller. -/
noncomputable def denote (tasks : List (Task N)) : ObservedCircuit (Reg N) :=
  tasks.foldr (taskDenote n q degree hn rows k) (.halt true)

/-- An event's meaning includes both measurement outcomes with their ACTUAL
supply continuations, including outcomes of zero Born weight. -/
noncomputable def tickDenote : Tick N → ObservedCircuit (Reg N)
  | .silent tail => denote n q degree hn rows k tail
  | .gate g tail => labelPrepend [g] (denote n q degree hn rows k tail)
  | .measure w p tail => .measure 2 (labelReadWire w)
      (fun b => denote n q degree hn rows k (supply n q degree p b tail))
  | .finish => .halt true

private theorem supply_reset (w : Fin N) (b : Fin 2) (tail : List (Task N)) :
    denote n q degree hn rows k (supply n q degree (.reset w) b tail) =
      labelResetMeasured w b (denote n q degree hn rows k tail) := by
  by_cases h : b = 0 <;> simp [supply, h, denote, taskDenote, labelResetMeasured]

/-- Exact local commuting law, proved by the executed task cases. No
well-formed-output certificate or semantic identity is an input. -/
theorem tick_correct (tasks : List (Task N)) :
    tickDenote n q degree hn rows k (tick n q degree hn rows k tasks) =
      denote n q degree hn rows k tasks := by
  cases tasks with
  | nil => rfl
  | cons task tail =>
    cases task with
    | word word => cases word <;> rfl
    | erase ws =>
      cases ws with
      | nil => rfl
      | cons w ws =>
        change Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit.measure 2 _ _ = _
        congr 1
        funext b
        exact supply_reset n q degree hn rows k w b _
    | reset ws history =>
      cases ws with
      | nil => rfl
      | cons w ws =>
        cases history with
        | nil => rfl
        | cons b history =>
          by_cases h : b = 0 <;>
            simp [tick, tickDenote, denote, taskDenote, oldLabelReset, labelResetMeasured, h]
    | read ws history =>
      cases ws with
      | nil => simp [tick, tickDenote, denote, taskDenote, oldLabelObserve, compilerSiteContinue]
      | cons w ws =>
        change Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit.measure 2 _ _ = _
        congr 1
        funext b
        simp [supply, denote, taskDenote, List.append_assoc]
    | fresh =>
      by_cases h : n = 2 ^ q <;>
        simp [tick, tickDenote, denote, taskDenote, freshFollow, h]
    | retry r success =>
      cases r with
      | zero => cases success <;> rfl
      | succ r =>
        cases success with
        | true => rfl
        | false =>
          simp only [tick, tickDenote, denote, List.foldr, taskDenote, retryFollow]
          rfl
    | flag r =>
      change Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit.measure 2 _ _ = _
      congr 1
      funext b
      by_cases h : b = 0 <;>
        simp [supply, h, denote, taskDenote, labelResetMeasured, compilerOldLabelWires]
    | outer m =>
      cases m with
      | zero => rfl
      | succ m =>
        simpa only [tick, tickDenote, denote, List.foldr, taskDenote, List.nil_append,
          stepFollow] using
          (repeatFollow_front n q degree hn rows k m
            (denote n q degree hn rows k tail)).symm

/-- The actual initialized observed program, with only its FINAL bool erased.
All physical matrices, branch order, multiplicity and measurement bits remain. -/
theorem initialTasks_actual (m : ℕ) :
    denote n q degree hn rows k (initialTasks n q degree m) =
      continueObserved (compilerInitializedProgram n q degree hn rows k m) (fun _ => .halt true) := by
  change labelPrepend (compilerVacuumWord n)
    (repeatFollow n q degree hn rows k m (.halt true)) =
    follow (compilerInitializedProgram n q degree hn rows k m) (.halt true)
  rw [compilerInitializedProgram, follow_prepend, repeatFollow_actual]

private def trialLength : ℕ :=
  (labelFairWord (compilerLabelWire n q degree) ++
    labelComparator (compilerLabelWire n q degree) (compilerFlag n q degree)
      (compilerWork n q degree) n).length

private def freshWeight : ℕ :=
  2 + (labelFairWord (compilerLabelWire n q degree)).length +
    (k + trialLength n q degree + 3)

private def readWeight (history : List (Fin 2)) : ℕ :=
  let site := oldLabelSelect n hn history
  2 + ((compilerSiteWord n q degree site (rows site)).length + 1) +
    ((siteEnvironment (siteWire n q degree site)).length + 1) +
    (3 * (compilerOldLabelWires n q degree).length + 1) + freshWeight n q degree k

/-- A termination rank, not a raw-machine clock or a unit-cost oracle. Its
computation and the full task representation still need a paid raw compiler. -/
def taskWeight : Task N → ℕ
  | .word word => word.length + 1
  | .erase ws => ws.length + 1
  | .reset ws _ => 3 * ws.length + 1
  | .read _ history => readWeight n q degree hn rows k history
  | .fresh => freshWeight n q degree k
  | .retry r _ => r + trialLength n q degree + 3
  | .flag _ => 1
  | .outer m => 1 + m * (readWeight n q degree hn rows k [] + 1)

def controlRank (tasks : List (Task N)) : ℕ :=
  (tasks.map (taskWeight n q degree hn rows k)).sum

private theorem silent_decreases (tasks tail : List (Task N))
    (h : tick n q degree hn rows k tasks = .silent tail) :
    controlRank n q degree hn rows k tail < controlRank n q degree hn rows k tasks := by
  cases tasks with
  | nil => cases h
  | cons task rest =>
    cases task with
    | word word =>
      cases word with
      | nil => cases h; simp only [controlRank, List.map_cons, List.sum_cons, taskWeight,
          List.length_nil]; omega
      | cons g gs => cases h
    | erase ws =>
      cases ws with
      | nil => cases h; simp only [controlRank, List.map_cons, List.sum_cons, taskWeight,
          List.length_nil]; omega
      | cons w ws => cases h
    | reset ws history =>
      cases ws with
      | nil => cases h; simp only [controlRank, List.map_cons, List.sum_cons, taskWeight,
          List.length_nil]; omega
      | cons w ws =>
        cases history with
        | nil => cases h; simp only [controlRank, List.map_cons, List.sum_cons, taskWeight,
            List.length_cons]; omega
        | cons b history =>
          by_cases hb : b = 0
          · simp only [tick, hb, if_true] at h
            cases h
            simp only [controlRank, List.map_cons, List.sum_cons, taskWeight, List.length_cons]
            omega
          · simp only [tick, hb, if_false] at h
            cases h
            simp only [controlRank, List.map_cons, List.sum_cons, taskWeight,
              List.length_cons, List.length_nil]
            omega
    | read ws history =>
      cases ws with
      | nil => cases h; simp only [controlRank, List.map_cons, List.sum_cons, taskWeight,
          readWeight, List.length_nil]; omega
      | cons w ws => cases h
    | fresh =>
      by_cases hf : n = 2 ^ q
      · simp only [tick, hf, if_true] at h
        cases h
        simp only [controlRank, List.map_cons, List.sum_cons, taskWeight, freshWeight]
        omega
      · simp only [tick, hf, if_false] at h
        cases h
        simp only [controlRank, List.map_cons, List.sum_cons, taskWeight, freshWeight]
        omega
    | retry r success =>
      cases r with
      | zero => cases h; simp only [controlRank, List.map_cons, List.sum_cons, taskWeight]; omega
      | succ r =>
        cases success with
        | true => cases h; simp only [controlRank, List.map_cons, List.sum_cons, taskWeight]; omega
        | false => cases h; simp only [controlRank, List.map_cons, List.sum_cons, taskWeight,
            trialLength]; omega
    | flag r => cases h
    | outer m =>
      cases m with
      | zero => cases h; simp only [controlRank, List.map_cons, List.sum_cons, taskWeight]; omega
      | succ m =>
        cases h
        simp only [controlRank, List.map_cons, List.sum_cons, taskWeight]
        simp only [Nat.succ_mul]
        omega

/-- Fuel bounds silent normalization only. A returned measurement pauses until
one actual current bit is supplied; no future outcome is an input. -/
def resume : ℕ → List (Task N) → Option (Tick N)
  | 0, _ => none
  | fuel + 1, tasks =>
      match tick n q degree hn rows k tasks with
      | .silent tail => resume fuel tail
      | event => some event

/-- Sufficient fuel cannot exhaust before the next real gate, measurement or
finish, and the returned event has exactly the remaining quantum denotation. -/
theorem resume_correct (fuel : ℕ) (tasks : List (Task N))
    (hf : controlRank n q degree hn rows k tasks < fuel) :
    ∃ event, resume n q degree hn rows k fuel tasks = some event ∧
      (∀ tail, event ≠ .silent tail) ∧
      tickDenote n q degree hn rows k event = denote n q degree hn rows k tasks := by
  induction fuel generalizing tasks with
  | zero => omega
  | succ fuel ih =>
    generalize he : tick n q degree hn rows k tasks = event
    cases event with
    | silent tail =>
      have hd := silent_decreases n q degree hn rows k tasks tail he
      obtain ⟨event, hr, hnonsilent, hden⟩ := ih tail (by omega)
      refine ⟨event, ?_, hnonsilent, ?_⟩
      · simpa only [resume, he] using hr
      · have ht := tick_correct n q degree hn rows k tasks
        rw [he] at ht
        exact hden.trans ht
    | gate g tail =>
      refine ⟨.gate g tail, ?_, ?_, ?_⟩
      · simp only [resume, he]
      · intro t h; cases h
      · simpa only [he] using tick_correct n q degree hn rows k tasks
    | measure w p tail =>
      refine ⟨.measure w p tail, ?_, ?_, ?_⟩
      · simp only [resume, he]
      · intro t h; cases h
      · simpa only [he] using tick_correct n q degree hn rows k tasks
    | finish =>
      refine ⟨.finish, ?_, ?_, ?_⟩
      · simp only [resume, he]
      · intro t h; cases h
      · simpa only [he] using tick_correct n q degree hn rows k tasks

/-- A total next-event operation, with the proved sufficient fuel. The full
rank calculation is real computation here and is not advertised as free. -/
def next (tasks : List (Task N)) : Option (Tick N) :=
  resume n q degree hn rows k (controlRank n q degree hn rows k tasks + 1) tasks

theorem next_correct (tasks : List (Task N)) :
    ∃ event, next n q degree hn rows k tasks = some event ∧
      (∀ tail, event ≠ .silent tail) ∧
      tickDenote n q degree hn rows k event = denote n q degree hn rows k tasks :=
  resume_correct n q degree hn rows k _ tasks (Nat.lt_succ_self _)

private def reply : Option (Tick N) → Except ProtocolError (Command N × State N)
  | some (.gate g tail) => .ok (.gate g, .running tail)
  | some (.measure w p tail) => .ok (.measure w, .pending w p tail)
  | some .finish => .ok (.finish, .finished)
  | _ => .error .internalExhaustion

/-- One legal request consumes no bit in running/finished state, and exactly
the present measurement bit in pending state. Invalid request order is rejected. -/
def request (state : State N) (bit : Option (Fin 2)) :
    Except ProtocolError (Command N × State N) :=
  match state, bit with
  | .running tasks, none => reply n q degree (next n q degree hn rows k tasks)
  | .pending _ p tasks, some b =>
      reply n q degree (next n q degree hn rows k (supply n q degree p b tasks))
  | .pending _ _ _, none => .error .missingFeedback
  | .finished, none => .ok (.finish, .finished)
  | _, some _ => .error .unsolicitedFeedback

/-- Exact quantum meaning of an outward command and its returned DATA state.
The measurement equation covers both possible current outcomes. -/
def ResponseDenotes (program : ObservedCircuit (Reg N)) : Command N × State N → Prop
  | (.gate g, .running tail) => program = labelPrepend [g] (denote n q degree hn rows k tail)
  | (.measure w, .pending w' p tail) => w = w' ∧ program =
      .measure 2 (labelReadWire w) (fun b =>
        denote n q degree hn rows k (supply n q degree p b tail))
  | (.finish, .finished) => program = .halt true
  | _ => False

/-- Actual no-feedback transaction: no silent reply or exhausted fuel can
escape to the caller. -/
theorem request_running (tasks : List (Task N)) :
    ∃ response, request n q degree hn rows k (.running tasks) none = .ok response ∧
      ResponseDenotes n q degree hn rows k (denote n q degree hn rows k tasks) response := by
  obtain ⟨event, he, hsilent, hd⟩ := next_correct n q degree hn rows k tasks
  cases event with
  | silent tail => exact False.elim (hsilent tail rfl)
  | gate g tail =>
    exact ⟨(.gate g, .running tail), by simp only [request, he, reply], hd.symm⟩
  | measure w p tail =>
    exact ⟨(.measure w, .pending w p tail), by simp only [request, he, reply], rfl, hd.symm⟩
  | finish => exact ⟨(.finish, .finished), by simp only [request, he, reply], hd.symm⟩

/-- Actual feedback transaction on the same residual data. Only this b is
supplied; no transcript, branch tree or correctness assumption is required. -/
theorem request_pending (w : Fin N) (p : Pending N) (tasks : List (Task N)) (b : Fin 2) :
    ∃ response, request n q degree hn rows k (.pending w p tasks) (some b) = .ok response ∧
      ResponseDenotes n q degree hn rows k
        (denote n q degree hn rows k (supply n q degree p b tasks)) response :=
  request_running n q degree hn rows k (supply n q degree p b tasks)

/-- The very first total request already consumes the actual initialized
preparation denotation, with its final terminal bit forgotten. -/
theorem initial_request (m : ℕ) :
    ∃ response, request n q degree hn rows k (.running (initialTasks n q degree m)) none =
      .ok response ∧ ResponseDenotes n q degree hn rows k
        (continueObserved (compilerInitializedProgram n q degree hn rows k m)
          (fun _ => .halt true)) response := by
  simpa only [initialTasks_actual] using
    request_running n q degree hn rows k (initialTasks n q degree m)

/-- Reachable read tasks retain precisely the unmeasured wire suffix; reset
tasks have one saved outcome per wire. Thus truncation cannot hide a lost bit. -/
def GoodTask : Task N → Prop
  | .read ws history => history.length + ws.length = q ∧
      ws = (compilerOldLabelWires n q degree).drop history.length
  | .reset ws history => ws.length = history.length
  | _ => True

def GoodPending : Pending N → Prop
  | .read ws history => history.length + 1 + ws.length = q ∧
      ws = (compilerOldLabelWires n q degree).drop (history.length + 1)
  | _ => True

def GoodTick : Tick N → Prop
  | .silent tasks | .gate _ tasks => ∀ task ∈ tasks, GoodTask n q degree task
  | .measure _ p tasks => GoodPending n q degree p ∧ ∀ task ∈ tasks, GoodTask n q degree task
  | .finish => True

theorem initialTasks_good (m : ℕ) :
    ∀ task ∈ initialTasks n q degree m, GoodTask n q degree task := by
  simp [initialTasks, GoodTask]

theorem supply_good (p : Pending N) (b : Fin 2) (tasks : List (Task N))
    (hp : GoodPending n q degree p) (ht : ∀ task ∈ tasks, GoodTask n q degree task) :
    ∀ task ∈ supply n q degree p b tasks, GoodTask n q degree task := by
  simp only [GoodTask] at ht
  cases p with
  | reset w =>
    by_cases hb : b = 0 <;> simp [supply, hb, GoodTask] <;> exact ht
  | read ws history =>
    simp only [supply, List.mem_cons, forall_eq_or_imp]
    exact ⟨by simpa only [GoodTask, GoodPending, List.length_append, List.length_singleton]
      using hp, ht⟩
  | accepted r =>
    by_cases hb : b = 0 <;> simp [supply, hb, GoodTask] <;> exact ht

theorem tick_good (tasks : List (Task N))
    (ht : ∀ task ∈ tasks, GoodTask n q degree task) :
    GoodTick n q degree (tick n q degree hn rows k tasks) := by
  cases tasks with
  | nil => trivial
  | cons task tail =>
    have hg := ht task (List.mem_cons_self ..)
    have hh : ∀ t ∈ tail, GoodTask n q degree t := fun t h => ht t (List.mem_cons_of_mem _ h)
    simp only [GoodTask] at hh
    cases task with
    | word word => cases word <;> simp [tick, GoodTick, GoodTask] <;> exact hh
    | erase ws => cases ws <;> simp [tick, GoodTick, GoodPending, GoodTask] <;> exact hh
    | reset ws history =>
      cases ws with
      | nil => exact hh
      | cons w ws =>
        cases history with
        | nil => exact hh
        | cons b history =>
          have hl : ws.length = history.length := Nat.succ.inj hg
          by_cases hb : b = 0 <;> simp [tick, GoodTick, GoodTask, hb, hl] <;> exact hh
    | read ws history =>
      cases ws with
      | nil =>
        have hl : (compilerOldLabelWires n q degree).length = history.length := by
          have h := hg.1
          simpa [compilerOldLabelWires] using h.symm
        simp [tick, GoodTick, GoodTask, hl]
        exact hh
      | cons w ws =>
        have hs : ws = (compilerOldLabelWires n q degree).drop (history.length + 1) := by
          have h := congrArg List.tail hg.2
          simpa only [List.tail_cons, List.tail_drop] using h
        exact ⟨⟨by have h := hg.1; simp only [List.length_cons] at h; omega, hs⟩, hh⟩
    | fresh =>
      by_cases hf : n = 2 ^ q <;> simp [tick, GoodTick, GoodTask, hf] <;> exact hh
    | retry r success =>
      cases r with
      | zero => exact hh
      | succ r => cases success <;> simp [tick, GoodTick, GoodTask] <;> exact hh
    | flag r => exact ⟨trivial, hh⟩
    | outer m =>
      cases m with
      | zero => exact hh
      | succ m =>
        have hw : (compilerOldLabelWires n q degree).length = q := by simp [compilerOldLabelWires]
        simp [tick, GoodTick, GoodTask, hw]
        exact hh

theorem resume_good (fuel : ℕ) (tasks : List (Task N)) (event : Tick N)
    (ht : ∀ task ∈ tasks, GoodTask n q degree task)
    (hr : resume n q degree hn rows k fuel tasks = some event) : GoodTick n q degree event := by
  induction fuel generalizing tasks with
  | zero => cases hr
  | succ fuel ih =>
    have hg := tick_good n q degree hn rows k tasks ht
    simp only [resume] at hr
    generalize he : tick n q degree hn rows k tasks = t at hr hg
    cases t with
    | silent tail => exact ih tail hg hr
    | gate g tail => cases hr; exact hg
    | measure w p tail => cases hr; exact hg
    | finish => cases hr; exact hg

end Data

/-- Only the final acceptance bit is forgotten. No leaf occurrence, Kraus
operator, measured outcome or cost field is discarded or renormalized. -/
def eraseTerminalLeaf {D : ℕ} (leaf : ObservedKrausLeaf D) : ObservedKrausLeaf D :=
  { leaf with accepted := true }

private theorem finish_leaves {D : ℕ} (O : Operator D) (p : ObservedCircuit (Fin D)) :
    observedKrausLeaves O (continueObserved p (fun _ => .halt true)) =
      (observedKrausLeaves O p).map eraseTerminalLeaf := by
  induction p with
  | halt b => rfl
  | step s p ih =>
    cases s <;>
      simp only [continueObserved, observedKrausLeaves, ih, List.map_map, Function.comp_def,
        eraseTerminalLeaf, Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend]
  | measure a label p ih =>
    simp only [continueObserved, observedKrausLeaves, List.map_flatten, List.map_ofFn,
      ih, List.map_map, Function.comp_def, eraseTerminalLeaf, Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend]
  | project P p r ihp ihr =>
    simp only [continueObserved, observedKrausLeaves, ihp, ihr, List.map_append, List.map_map,
      Function.comp_def, eraseTerminalLeaf, Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend]

private theorem finish_relabel {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (p : ObservedCircuit I) :
    relabelObserved e (continueObserved p (fun _ => .halt true)) =
      continueObserved (relabelObserved e p) (fun _ => .halt true) := by
  induction p with
  | halt b => rfl
  | step s p ih => cases s <;> simp only [continueObserved, relabelObserved, ih]
  | measure a label p ih => simp only [continueObserved, relabelObserved, ih]
  | project P p r ihp ihr => simp only [continueObserved, relabelObserved, ihp, ihr]

/-- Full ordered raw-leaf correspondence to the SAME initialized program.
This retains every zero-weight branch and every measurement/cost field. -/
theorem initialTasks_raw_leaves (n q degree : ℕ) (hn : 0 < n)
    (rows : Fin n → List (Fin n)) (k m : ℕ) (O : Operator (2 ^ compilerQubits n q degree)) :
    observedKrausLeaves O (relabelObserved (bitVecEquiv _)
      (denote n q degree hn rows k (initialTasks n q degree m))) =
    (observedKrausLeaves O (relabelObserved (bitVecEquiv _)
      (compilerInitializedProgram n q degree hn rows k m))).map eraseTerminalLeaf := by
  rw [initialTasks_actual, finish_relabel, finish_leaves]

/-- Genuine unconditional physical output, for every complex operator. This
does not preserve an accepted-filter event or claim a classical cost bound. -/
theorem initialTasks_channel_map {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (k m : ℕ)
    (A : Operator (2 ^ compilerQubits n q degree)) :
    labelQuantumMap (denote n q degree hn rows k (initialTasks n q degree m)) A =
      (compilerInitializedChannel G q degree hn rows hrows hmem hdegree k m).map A := by
  change leafMap _ A = leafMap _ A
  rw [leafMap_eq_list, leafMap_eq_list, initialTasks_raw_leaves, List.map_map]
  rfl

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.ControllerExecution

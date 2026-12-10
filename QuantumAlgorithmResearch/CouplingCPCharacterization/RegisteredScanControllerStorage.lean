import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanController
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Reachable value storage of the actual data controller. These bounds count
stored list cells and counters, not pointer sharing, transition heap peaks,
serialization bits or a machine clock. The caller's fixed configuration is
additional input data. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanControllerStorage
set_option autoImplicit false
set_option maxHeartbeats 500000
open RegisteredScanController FixedWord

variable {N : ℕ}

def Suffix {A : Type} (tail parent : List A) : Prop :=
  ∃ pref, parent = pref ++ tail

theorem suffix_refl {A : Type} (l : List A) : Suffix l l := ⟨[], rfl⟩

theorem suffix_tail {A : Type} {a : A} {tail parent : List A}
    (h : Suffix (a :: tail) parent) : Suffix tail parent := by
  obtain ⟨pref, hp⟩ := h
  refine ⟨pref ++ [a], ?_⟩
  simpa only [List.append_assoc, List.singleton_append] using hp

theorem suffix_length {A : Type} {tail parent : List A}
    (h : Suffix tail parent) : tail.length ≤ parent.length := by
  obtain ⟨pref, rfl⟩ := h
  simp only [List.length_append]
  omega

/-- The complete reachable phase shapes. A reset remembers only the one
wire just measured; its gate word is a suffix of that single X. -/
inductive Shape (word : List FiniteGateCode) (ws : List (Fin N))
    (swap : List FiniteGateCode) (j : ℕ) : State N → Prop where
  | empty : Shape word ws swap j (.running [])
  | loop (k : ℕ) (hk : k ≤ j) : Shape word ws swap j (.running [.repeat k])
  | source (k : ℕ) (hk : k < j) (w : List FiniteGateCode) (hw : Suffix w word) :
      Shape word ws swap j (.running [.word w, .erase ws, .word swap, .repeat k])
  | erase (k : ℕ) (hk : k < j) (u : List (Fin N)) (hu : Suffix u ws) :
      Shape word ws swap j (.running [.erase u, .word swap, .repeat k])
  | reset (k : ℕ) (hk : k < j) (a : Fin N) (u : List (Fin N))
      (hu : Suffix (a :: u) ws) (z : List FiniteGateCode) (hz : Suffix z [.x a.val]) :
      Shape word ws swap j (.running [.word z, .erase u, .word swap, .repeat k])
  | returned (k : ℕ) (hk : k < j) (v : List FiniteGateCode) (hv : Suffix v swap) :
      Shape word ws swap j (.running [.word v, .repeat k])
  | pending (k : ℕ) (hk : k < j) (a : Fin N) (u : List (Fin N))
      (hu : Suffix (a :: u) ws) :
      Shape word ws swap j (.pending a [.erase u, .word swap, .repeat k])
  | finished : Shape word ws swap j .finished

variable (word : List FiniteGateCode) (ws : List (Fin N))
  (swap : List FiniteGateCode) (j : ℕ)

theorem initial_shape : Shape word ws swap j (initial j) := .loop j (Nat.le_refl j)

theorem tick_shape {tasks : List (Task N)}
    (hs : Shape word ws swap j (.running tasks)) :
    Shape word ws swap j (tickResult (tick word ws swap tasks)).2 := by
  cases hs with
  | empty => exact .finished
  | loop k hk =>
    cases k with
    | zero => exact .empty
    | succ k => exact .source k (by omega) word (suffix_refl word)
  | source k hk w hw =>
    cases w with
    | nil => exact .erase k hk ws (suffix_refl ws)
    | cons g gs => exact .source k hk gs (suffix_tail hw)
  | erase k hk u hu =>
    cases u with
    | nil => exact .returned k hk swap (suffix_refl swap)
    | cons a rest => exact .pending k hk a rest hu
  | reset k hk a u hu z hz =>
    cases z with
    | nil => exact .erase k hk u (suffix_tail hu)
    | cons g gs => exact .reset k hk a u hu gs (suffix_tail hz)
  | returned k hk v hv =>
    cases v with
    | nil => exact .loop k (Nat.le_of_lt hk)
    | cons g gs => exact .returned k hk gs (suffix_tail hv)

/-- Every accepted actual protocol transition preserves the phase invariant. -/
theorem advance_shape {s t : State N} {feedback : Option (Fin 2)} {event : Event N}
    (hs : Shape word ws swap j s)
    (h : advance word ws swap s feedback = .ok (event, t)) :
    Shape word ws swap j t := by
  cases s with
  | running tasks =>
    cases feedback with
    | some o => simp [advance] at h
    | none =>
      have he : tickResult (tick word ws swap tasks) = (event,t) := Except.ok.inj h
      have ht := congrArg Prod.snd he
      change (tickResult (tick word ws swap tasks)).2 = t at ht
      rw [← ht]
      exact tick_shape word ws swap j hs
  | pending a tail =>
    cases hs with
    | pending k hk a u hu =>
      cases feedback with
      | none => simp [advance] at h
      | some o =>
        simp only [advance, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        by_cases ho : o = 0
        · simpa only [supply, ho, if_true] using
            (Shape.erase k hk u (suffix_tail hu) : Shape word ws swap j _)
        · simpa only [supply, ho, if_false] using
            (Shape.reset k hk a u hu [.x a.val] (suffix_refl _) : Shape word ws swap j _)
  | finished => cases feedback <;> simp [advance] at h

theorem execution_shape {k : ℕ} {s t : State N}
    (h : Execution word ws swap k s t) (hs : Shape word ws swap j s) :
    Shape word ws swap j t := by
  revert hs
  induction h with
  | nil s => exact fun hs => hs
  | step feedback event h rest ih =>
    intro hs
    exact ih (advance_shape word ws swap j hs h)

theorem initial_execution_shape {k : ℕ} {t : State N}
    (h : Execution word ws swap k (initial j) t) : Shape word ws swap j t :=
  execution_shape word ws swap j h (initial_shape word ws swap j)

def stateTasks : State N → List (Task N)
  | .running tasks => tasks
  | .pending _ tasks => tasks
  | .finished => []

def taskPayload : Task N → ℕ
  | .word w => w.length
  | .erase u => u.length
  | .repeat _ => 0

/-- Stored gate-code cells plus wire-list cells, including the pending wire. -/
def statePayload (s : State N) : ℕ :=
  ((stateTasks s).map taskPayload).sum + match s with
    | .pending _ _ => 1
    | _ => 0

def taskCounters : Task N → List ℕ
  | .repeat k => [k]
  | _ => []

def stateCounters (s : State N) : List ℕ := (stateTasks s).flatMap taskCounters

/-- Linear value payload, four tasks and one bounded repetition counter.
No assumption about physical pointer sharing is used. -/
theorem shape_bounds {s : State N} (hs : Shape word ws swap j s) :
    (stateTasks s).length ≤ 4 ∧ statePayload s ≤ word.length+swap.length+ws.length ∧
      (stateCounters s).length ≤ 1 ∧ ∀ k ∈ stateCounters s, k ≤ j := by
  cases hs with
  | empty => simp [stateTasks, statePayload, stateCounters]
  | loop k hk =>
    simp [stateTasks, statePayload, stateCounters, taskPayload, taskCounters, hk]
  | source k hk w hw =>
    have hl := suffix_length hw
    simp [stateTasks, statePayload, stateCounters, taskPayload, taskCounters]
    omega
  | erase k hk u hu =>
    have hl := suffix_length hu
    simp [stateTasks, statePayload, stateCounters, taskPayload, taskCounters]
    omega
  | reset k hk a u hu z hz =>
    have hl := suffix_length hu
    have hzlen := suffix_length hz
    simp only [List.length_cons, List.length_nil] at hl hzlen
    simp [stateTasks, statePayload, stateCounters, taskPayload, taskCounters]
    omega
  | returned k hk v hv =>
    have hl := suffix_length hv
    simp [stateTasks, statePayload, stateCounters, taskPayload, taskCounters]
    omega
  | pending k hk a u hu =>
    have hl := suffix_length hu
    simp only [List.length_cons] at hl
    simp [stateTasks, statePayload, stateCounters, taskPayload, taskCounters]
    omega
  | finished => simp [stateTasks, statePayload, stateCounters]

theorem initial_execution_storage {k : ℕ} {s : State N}
    (h : Execution word ws swap k (initial j) s) :
    (stateTasks s).length ≤ 4 ∧ statePayload s ≤ word.length+swap.length+ws.length ∧
      (stateCounters s).length ≤ 1 ∧ ∀ r ∈ stateCounters s, r ≤ j :=
  shape_bounds word ws swap j (initial_execution_shape word ws swap j h)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanControllerStorage

import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanTrivialMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredGate
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanEventRecord
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Configured empty-task and final transactions

The single underlying finite machine reads the branch prefix from tape. Each
response is forward data: mode 0 carries the complete next running envelope;
mode 11 carries a finish event and the complete finished envelope. This is a
local return convention, not a paid global dispatcher or mode-reader theorem.
It neither generates the configuration nor executes quantum operations.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredTrivial
set_option autoImplicit false
open Turing
open RegisteredScanController
open RegisteredScanTrivialMachine (Kind)
variable {N : ℕ}

/-- The terminal branch is the empty task list, not an already finished state. -/
def before : Kind → List (Task N) → State N
  | .emptyWord,ts => .running (.word []::ts)
  | .emptyErase,ts => .running (.erase []::ts)
  | .zeroRepeat,ts => .running (.repeat 0::ts)
  | .finish,_ => .running []

def after : Kind → List (Task N) → State N
  | .finish,_ => .finished
  | _,ts => .running ts

def event : Kind → Event N
  | .finish => .finish
  | _ => .silent

/-- Configuration bytes survive every branch. The final branch has no task tail. -/
def suffix (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    (kind : Kind) (ts : List (Task N)) : Bits :=
  match kind with
  | .finish => RegisteredScanConfiguredGate.configBits W ws V
  | _ => RegisteredScanControlBits.tasks ts++RegisteredScanConfiguredGate.configBits W ws V

/-- The mode header is real output. Silent output carries a forward next
state, not the reversed request used as raw-machine input. -/
def response (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    (kind : Kind) (ts : List (Task N)) : Bits :=
  match kind with
  | .finish => [true,true]++RegisteredScanEventRecord.bits .finish++
      RegisteredScanConfiguredGate.envelope W ws V .finished
  | _ => false::RegisteredScanConfiguredGate.envelope W ws V (.running ts)

theorem advance_correct (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (kind : Kind) (ts : List (Task N)) :
    advance W ws V (before kind ts) none=.ok (event kind,after kind ts) := by
  cases kind <;> rfl

/-- These three silent transitions and the final transition preserve the
existing observed denotation, including the terminal false halt. -/
theorem denotation_correct (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (kind : Kind) (ts : List (Task N)) :
    stateDenote W ws V (after kind ts)=stateDenote W ws V (before kind ts) := by
  cases kind <;> rfl



/-- The exact branch bytes include the word terminator, nil wire list, or
zero counter. In particular the branch lengths are 10, 5, 5, and 2. -/
theorem request_factor (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (kind : Kind) (ts : List (Task N)) :
    RegisteredScanConfiguredGate.request W ws V (before kind ts)=
      (RegisteredScanTrivialMachine.prefixBits kind++suffix W ws V kind ts).reverse := by
  cases kind <;>
    simp [RegisteredScanConfiguredGate.request,RegisteredScanConfiguredGate.envelope,
      before,suffix,RegisteredScanTrivialMachine.prefixBits,RegisteredScanControlBits.state,
      RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,RegisteredScanControlBits.word,
      RegisteredScanControlBits.natList,show natBits 0=[false] by rfl,List.append_assoc]

/-- A silent return contains a forward envelope and mode 0. A final return
contains mode 11, the finish event and the forward finished envelope. -/
theorem response_factor (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (kind : Kind) (ts : List (Task N)) :
    response W ws V kind ts=RegisteredScanTrivialMachine.replyBits kind (suffix W ws V kind ts) := by
  cases kind <;>
    simp [response,suffix,RegisteredScanTrivialMachine.replyBits,
      RegisteredScanTrivialMachine.replyHeader,
      RegisteredScanConfiguredGate.envelope,RegisteredScanControlBits.state,
      RegisteredScanEventRecord.bits]

/-- One fixed machine covers all four branches and all runtime configurations.
Its square budget includes every task/configuration byte. The final branch
ignores the theorem's auxiliary `ts`: its actual input has no task-list tail.
No output-mode parser or other controller branch is supplied by this theorem. -/
theorem raw_configured_trivial :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (kind : Kind) (ts : List (Task N)),
      let D := 1+(suffix W ws V kind ts).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (before kind ts))
        (response W ws V kind ts) (C*D^2) (C*D^2) ∧
      advance W ws V (before kind ts) none=.ok (event kind,after kind ts) ∧
      stateDenote W ws V (after kind ts)=stateDenote W ws V (before kind ts) := by
  obtain ⟨q,M,C,hC,hM⟩ := RegisteredScanTrivialMachine.raw_machine
  refine ⟨q,M,C,hC,?_⟩
  intro N W ws V kind ts
  dsimp only
  refine ⟨?_,advance_correct W ws V kind ts,denotation_correct W ws V kind ts⟩
  rw [request_factor,response_factor]
  exact hM kind (suffix W ws V kind ts)



/-- A single composed machine handles the three canonical silent branches
and actually consumes their mode cell before producing the reversed next
request. The finish branch is excluded; no global mode dispatcher is claimed. -/
theorem raw_silent_continuation :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0 < C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N))
        (V : List FiniteGateCode) (kind : Kind) (ts : List (Task N)),
      kind≠.finish →
      let D := 1+(suffix W ws V kind ts).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (before kind ts))
        (RegisteredScanConfiguredGate.request W ws V (after kind ts)) (C*D^2) (C*D^2) ∧
      advance W ws V (before kind ts) none=.ok (.silent,after kind ts) ∧
      stateDenote W ws V (after kind ts)=stateDenote W ws V (before kind ts) := by
  obtain ⟨qB,MB,CB,hCB,hB⟩ := raw_configured_trivial
  obtain ⟨qR,MR,CR,hCR,hR⟩ := RegisteredScanTrivialMachine.raw_silent_resume
  refine ⟨(qB+1)+qR,composeMachine MB MR,CB+4*CR+1,by omega,?_⟩
  intro N W ws V kind ts hkind
  dsimp only
  let D := 1+(suffix W ws V kind ts).length
  let envelope := RegisteredScanConfiguredGate.envelope W ws V (after kind ts)
  let E := 1+envelope.length
  have heq : envelope=false::suffix W ws V kind ts := by
    cases kind with
    | emptyWord => rfl
    | emptyErase => rfl
    | zeroRepeat => rfl
    | finish => exact False.elim (hkind rfl)
  have hresp : response W ws V kind ts=false::envelope := by
    cases kind with
    | emptyWord => rfl
    | emptyErase => rfl
    | zeroRepeat => rfl
    | finish => exact False.elim (hkind rfl)
  have hev : event (N:=N) kind=.silent := by
    cases kind with
    | emptyWord => rfl
    | emptyErase => rfl
    | zeroRepeat => rfl
    | finish => exact False.elim (hkind rfl)
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hE : E ≤ 2*D := by
    dsimp only [E]
    rw [heq,List.length_cons]
    dsimp only [D]
    omega
  have hsq : 1 ≤ D^2 := Nat.one_le_pow 2 D hD
  obtain ⟨hbRun,hadvance,hdenote⟩ := hB W ws V kind ts
  refine ⟨?_,?_,hdenote⟩
  · have hr := hR envelope
    rw [← hresp] at hr
    change Runs MR (response W ws V kind ts)
      (RegisteredScanConfiguredGate.request W ws V (after kind ts)) (CR*E^2) (CR*E^2) at hr
    have hrf : CR*E^2 ≤ 4*CR*D^2 := by
      have h := Nat.mul_le_mul_left CR (Nat.pow_le_pow_left hE 2)
      nlinarith
    have hclock : CB*D^2+CR*E^2+1 ≤ (CB+4*CR+1)*D^2 := by nlinarith
    have hsB : CB*D^2 ≤ (CB+4*CR+1)*D^2 :=
      Nat.mul_le_mul_right (D^2) (by omega)
    have hsR : CR*E^2 ≤ (CB+4*CR+1)*D^2 :=
      hrf.trans (Nat.mul_le_mul_right (D^2) (by omega))
    exact compose_runs MB MR
      (RegisteredScanConfiguredGate.request W ws V (before kind ts)) (response W ws V kind ts)
      (RegisteredScanConfiguredGate.request W ws V (after kind ts))
      (CB*D^2) (CB*D^2) (CR*E^2) (CR*E^2)
      ((CB+4*CR+1)*D^2) ((CB+4*CR+1)*D^2)
      hbRun hr hclock hsB hsR
  · simpa only [hev] using hadvance

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanConfiguredTrivial

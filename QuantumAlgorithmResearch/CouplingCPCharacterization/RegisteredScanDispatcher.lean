import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDispatcherPrefix
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDispatcherActions
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDispatcherRepeat
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredInitialRepeatMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanEventRecord
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A running transaction has a forward, mode-framed result. Its finite
machine must read the branch from tape; reachability is used only to justify
the singleton positive-repeat domain. No quantum action, physical outcome
source, global reply-mode reader or repeated driver execution is supplied by
the one-step contract. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDispatcher
set_option autoImplicit false
open Turing
open RegisteredScanController
variable {N : ℕ}

/-- The output format describes bytes, not an unpaid runtime dispatcher. -/
def reply (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (event : Event N) (next : State N) : Bits :=
  match event with
  | .silent => false::RegisteredScanConfiguredGate.envelope W ws V next
  | .gate g => [true,false]++RegisteredScanEventRecord.bits (.gate g)++
      RegisteredScanConfiguredGate.envelope W ws V next
  | .measure w => [true,false]++RegisteredScanEventRecord.bits (.measure w.val)++
      RegisteredScanConfiguredGate.envelope W ws V next
  | .finish => [true,true]++RegisteredScanEventRecord.bits .finish++
      RegisteredScanConfiguredGate.envelope W ws V next


private theorem quad_budget {d D k : ℕ} (hd : d≤D) (hD : 1≤D) (hk : k≤2000000000) :
    k*d^2≤2000000000*D^3 := by
  have hp : D^2≤D^3 := by nlinarith [Nat.mul_le_mul_left (D^2) hD]
  exact (Nat.mul_le_mul_left k (Nat.pow_le_pow_left hd 2)).trans
    ((Nat.mul_le_mul_right (D^2) hk).trans (Nat.mul_le_mul_left 2000000000 hp))

private theorem cube_budget {d D k : ℕ} (hd : d≤D) (hk : k≤2000000000) :
    k*d^3≤2000000000*D^3 :=
  (Nat.mul_le_mul_left k (Nat.pow_le_pow_left hd 3)).trans
    (Nat.mul_le_mul_right (D^3) hk)

/-- One actual stack transaction, including an output-size receipt. -/
def CompleteAt (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    (ts : List (Task N)) (v : RegisteredScanDispatcherCore.Local) : Prop :=
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution RegisteredScanDispatcherCore.program
      ⟨some .probe,v,RegisteredScanDispatcherCore.readerOnly
        (RegisteredScanConfiguredGate.envelope W ws V (.running ts))⟩
      ⟨none,last,RegisteredScanDispatcherCore.replyOnly
        (reply W ws V (tickResult (tick W ws V ts)).1 (tickResult (tick W ws V ts)).2).reverse⟩
      (2000000000*(1+(RegisteredScanConfiguredGate.envelope W ws V (.running ts)).length)^3) ∧
      (reply W ws V (tickResult (tick W ws V ts)).1 (tickResult (tick W ws V ts)).2).length ≤
        32*(1+(RegisteredScanConfiguredGate.envelope W ws V (.running ts)).length)

private theorem complete_finish (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode)  (v : RegisteredScanDispatcherCore.Local) :
    CompleteAt W ws V [] v := by
  unfold CompleteAt
  let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running [])).length
  have hD : 1≤D := by dsimp [D]; omega
  obtain ⟨last,h⟩ := RegisteredScanDispatcherActions.trivial_transaction .finish
    (RegisteredScanConfiguredGate.configBits W ws V) v
  have hd : 1+(RegisteredScanConfiguredGate.configBits W ws V).length≤D := by
    simp [D,RegisteredScanConfiguredGate.envelope,RegisteredScanControlBits.state,
      RegisteredScanControlBits.tasks]
    omega
  refine ⟨last,?_,?_⟩
  · simpa [D,reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,
      RegisteredScanTrivialMachine.prefixBits,RegisteredScanTrivialMachine.replyBits,
      RegisteredScanTrivialMachine.replyHeader,RegisteredScanEventRecord.bits,List.append_assoc]
      using h.mono (quad_budget hd hD (by decide))
  · simp [reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,
      RegisteredScanEventRecord.bits,show (natBits 6).length=7 by rfl]
    omega

private theorem complete_empty_word (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (tail : List (Task N)) (v : RegisteredScanDispatcherCore.Local) :
    CompleteAt W ws V (.word []::tail) v := by
  unfold CompleteAt
  let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running (.word []::tail))).length
  have hD : 1≤D := by dsimp [D]; omega
  obtain ⟨last,h⟩ := RegisteredScanDispatcherActions.trivial_transaction .emptyWord
    (RegisteredScanControlBits.tasks tail++RegisteredScanConfiguredGate.configBits W ws V) v
  have hd : 1+(RegisteredScanControlBits.tasks tail++
      RegisteredScanConfiguredGate.configBits W ws V).length≤D := by
    simp [D,RegisteredScanConfiguredGate.envelope,RegisteredScanControlBits.state,
      RegisteredScanControlBits.tasks,RegisteredScanControlBits.task]
    omega
  refine ⟨last,?_,?_⟩
  · simpa [D,reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,
      RegisteredScanControlBits.word_nil,RegisteredScanTrivialMachine.prefixBits,
      RegisteredScanTrivialMachine.replyBits,RegisteredScanTrivialMachine.replyHeader,List.append_assoc]
      using h.mono (quad_budget hd hD (by decide))
  · simp [reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task]
    omega

private theorem complete_gate (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (g : FiniteGateCode) (gs : List FiniteGateCode) (tail : List (Task N)) (v : RegisteredScanDispatcherCore.Local) :
    CompleteAt W ws V (.word (g::gs)::tail) v := by
  unfold CompleteAt
  let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running (.word (g::gs)::tail))).length
  have hD : 1≤D := by dsimp [D]; omega
  let T := RegisteredScanControlBits.word gs++RegisteredScanControlBits.tasks tail++
    RegisteredScanConfiguredGate.configBits W ws V
  obtain ⟨last,h⟩ := RegisteredScanDispatcherActions.gate_transaction g T v
  have hd : 1+(RegisteredScanGateRecord.bits g).length+T.length≤D := by
    simp [D,T,RegisteredScanConfiguredGate.envelope,RegisteredScanControlBits.state,
      RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,RegisteredScanControlBits.word_cons]
    omega
  refine ⟨last,?_,?_⟩
  · simpa [D,T,reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,
      RegisteredScanControlBits.word_cons,RegisteredScanGatePacketMachine.header,
      RegisteredScanEventRecord.bits,List.append_assoc]
      using h.mono (quad_budget hd hD (by decide))
  · simp [reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,
      RegisteredScanControlBits.word_cons,RegisteredScanEventRecord.bits]
    omega

private theorem complete_empty_erase (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (tail : List (Task N)) (v : RegisteredScanDispatcherCore.Local) :
    CompleteAt W ws V (.erase []::tail) v := by
  unfold CompleteAt
  let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running (.erase []::tail))).length
  have hD : 1≤D := by dsimp [D]; omega
  obtain ⟨last,h⟩ := RegisteredScanDispatcherActions.trivial_transaction .emptyErase
    (RegisteredScanControlBits.tasks tail++RegisteredScanConfiguredGate.configBits W ws V) v
  have hd : 1+(RegisteredScanControlBits.tasks tail++
      RegisteredScanConfiguredGate.configBits W ws V).length≤D := by
    simp [D,RegisteredScanConfiguredGate.envelope,RegisteredScanControlBits.state,
      RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,RegisteredScanControlBits.natList]
    omega
  refine ⟨last,?_,?_⟩
  · simpa [D,reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,
      RegisteredScanControlBits.natList,RegisteredScanTrivialMachine.prefixBits,
      RegisteredScanTrivialMachine.replyBits,RegisteredScanTrivialMachine.replyHeader,List.append_assoc]
      using h.mono (quad_budget hd hD (by decide))
  · simp [reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,
      RegisteredScanControlBits.natList]
    omega

private theorem complete_measure (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (w : Fin N) (rest : List (Fin N)) (tail : List (Task N)) (v : RegisteredScanDispatcherCore.Local) :
    CompleteAt W ws V (.erase (w::rest)::tail) v := by
  unfold CompleteAt
  let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running (.erase (w::rest)::tail))).length
  have hD : 1≤D := by dsimp [D]; omega
  let T := RegisteredScanControlBits.natList (rest.map Fin.val)++
    RegisteredScanControlBits.tasks tail++RegisteredScanConfiguredGate.configBits W ws V
  obtain ⟨last,h⟩ := RegisteredScanDispatcherActions.measure_transaction w.val T v
  have hd : 1+(natBits w.val).length+T.length≤D := by
    simp [D,T,RegisteredScanConfiguredGate.envelope,RegisteredScanControlBits.state,
      RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,RegisteredScanControlBits.natList]
    omega
  refine ⟨last,?_,?_⟩
  · simpa [D,T,reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,
      RegisteredScanControlBits.natList,RegisteredScanMeasureMachine.header,
      RegisteredScanMeasureMachine.response,RegisteredScanEventRecord.bits,List.append_assoc]
      using h.mono (quad_budget hd hD (by decide))
  · simp [reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,
      RegisteredScanControlBits.natList,RegisteredScanEventRecord.bits,
      show (natBits 5).length=7 by rfl]
    omega

private theorem complete_zero (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (tail : List (Task N)) (v : RegisteredScanDispatcherCore.Local) :
    CompleteAt W ws V (.repeat 0::tail) v := by
  unfold CompleteAt
  let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running (.repeat 0::tail))).length
  have hD : 1≤D := by dsimp [D]; omega
  obtain ⟨last,h⟩ := RegisteredScanDispatcherActions.trivial_transaction .zeroRepeat
    (RegisteredScanControlBits.tasks tail++RegisteredScanConfiguredGate.configBits W ws V) v
  have hd : 1+(RegisteredScanControlBits.tasks tail++
      RegisteredScanConfiguredGate.configBits W ws V).length≤D := by
    simp [D,RegisteredScanConfiguredGate.envelope,RegisteredScanControlBits.state,
      RegisteredScanControlBits.tasks,RegisteredScanControlBits.task]
    omega
  refine ⟨last,?_,?_⟩
  · simpa [D,reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,
      RegisteredScanTrivialMachine.prefixBits,RegisteredScanTrivialMachine.replyBits,
      RegisteredScanTrivialMachine.replyHeader,show natBits 0=[false] by rfl,List.append_assoc]
      using h.mono (quad_budget hd hD (by decide))
  · simp [reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task]
    omega

private theorem complete_positive (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) (v : RegisteredScanDispatcherCore.Local) :
    CompleteAt W ws V [.repeat (j+1)] v := by
  unfold CompleteAt
  let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running [.repeat (j+1)])).length
  have hD : 1≤D := by dsimp [D]; omega
  obtain ⟨last,h⟩ := RegisteredScanDispatcherRepeat.transaction_poly N W ws V j v
  have hd : 1+(RegisteredScanConfiguredGate.configBits W ws V).length+(natBits (j+1)).length≤D := by
    simp [D,RegisteredScanConfiguredGate.envelope,RegisteredScanControlBits.state,
      RegisteredScanControlBits.tasks,RegisteredScanControlBits.task]
    omega
  refine ⟨last,?_,?_⟩
  · simpa [D,reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
      RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,
      RegisteredScanConfiguredInitialRepeatBits.body,RegisteredScanConfiguredInitialRepeatBits.taskPrefix,
      List.append_assoc]
      using h.mono (cube_budget hd (by decide))
  · have hsize := RegisteredScanConfiguredInitialRepeatBits.request_expanded_length_le W ws V j
    rw [RegisteredScanConfiguredInitialRepeatBits.request_expanded,List.length_reverse] at hsize
    have hlen : (reply W ws V
        (tickResult (tick W ws V [.repeat (j+1)])).1
        (tickResult (tick W ws V [.repeat (j+1)])).2).length =
          1+(RegisteredScanConfiguredInitialRepeatBits.body W ws V j++
            RegisteredScanConfiguredGate.configBits W ws V).length := by
      simp [reply,tick,tickResult,RegisteredScanConfiguredGate.envelope,
        RegisteredScanControlBits.state,RegisteredScanControlBits.tasks,RegisteredScanControlBits.task,
        RegisteredScanConfiguredInitialRepeatBits.body,RegisteredScanConfiguredInitialRepeatBits.taskPrefix,
        List.append_assoc]
      omega
    rw [hlen]
    change _≤32*D
    omega



/-- All branches use the same program. Reachability is needed only for
its positive-repeat singleton domain; it does not select a machine. -/
theorem complete (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    {n steps : ℕ} {ts : List (Task N)}
    (hex : Execution W ws V steps (initial n) (.running ts))
    (v : RegisteredScanDispatcherCore.Local) : CompleteAt W ws V ts v := by
  cases ts with
  | nil => exact complete_finish W ws V v
  | cons task tail =>
    cases task with
    | word gs =>
      cases gs with
      | nil => exact complete_empty_word W ws V tail v
      | cons g gs => exact complete_gate W ws V g gs tail v
    | erase rest =>
      cases rest with
      | nil => exact complete_empty_erase W ws V tail v
      | cons w rest => exact complete_measure W ws V w rest tail v
    | «repeat» r =>
      cases r with
      | zero => exact complete_zero W ws V tail v
      | succ j =>
        have ht := (RegisteredScanConfiguredInitialRepeatMachine.reachable_repeat_tail W ws V hex).1
        subst tail
        exact complete_positive W ws V j v

/-- One fixed raw machine handles every reachable running request, selecting
its branch from tape. The cubic bound includes the complete input/output and
mode construction. Quantum actions, mode consumption and the repeated driver
remain outside this single classical transaction. -/
theorem raw_step :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
        {n steps : ℕ} {ts : List (Task N)},
      Execution W ws V steps (initial n) (.running ts) →
      let pair := tickResult (tick W ws V ts)
      let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running ts)).length
      Runs M (RegisteredScanConfiguredGate.request W ws V (.running ts))
        (reply W ws V pair.1 pair.2) (C*D^3) (C*D^3) ∧
      advance W ws V (.running ts) none=.ok pair := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler RegisteredScanDispatcherCore.program
    (.bank .reader : RegisteredScanDispatcherCore.Slot) (.reply : RegisteredScanDispatcherCore.Slot)
  refine ⟨q,M,2000010000*C,Nat.mul_pos (by decide) hC,?_⟩
  intro N W ws V n steps ts hex
  dsimp only
  obtain ⟨last,⟨ticks,hr,hc⟩,hsize⟩ := complete W ws V hex default
  let input := RegisteredScanConfiguredGate.request W ws V (.running ts)
  let output := reply W ws V (tickResult (tick W ws V ts)).1 (tickResult (tick W ws V ts)).2
  let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running ts)).length
  have hD : 1≤D := by dsimp [D]; omega
  have hD2 : D^2≤D^3 := by nlinarith [Nat.mul_le_mul_left (D^2) hD]
  have hrun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun RegisteredScanDispatcherCore.program ticks
      (TM2.init (.bank .reader : RegisteredScanDispatcherCore.Slot) input.reverse)=
      some ⟨none,last,Function.update (fun _ => []) (.reply : RegisteredScanDispatcherCore.Slot) output.reverse⟩ := by
    dsimp only [input,RegisteredScanConfiguredGate.request]
    rw [List.reverse_reverse,RegisteredScanDispatcherCore.init_eq,← RegisteredScanDispatcherCore.replyOnly_eq]
    exact hr
  have hraw := hM input output ticks last hrun
  have hi : 1+input.length=D := by simp [input,D,RegisteredScanConfiguredGate.request]
  have ho : 1+output.length≤33*D := by
    change output.length≤32*D at hsize
    omega
  have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock RegisteredScanDispatcherCore.program ticks
      (TM2.init (.bank .reader : RegisteredScanDispatcherCore.Slot) input.reverse)≤2000000000*D^3 := by
    dsimp only [input,RegisteredScanConfiguredGate.request]
    rw [List.reverse_reverse,RegisteredScanDispatcherCore.init_eq]
    exact hc
  have ho2 := Nat.pow_le_pow_left ho 2
  have hs : (1+input.length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock RegisteredScanDispatcherCore.program ticks
        (TM2.init (.bank .reader : RegisteredScanDispatcherCore.Slot) input.reverse)+
      (1+output.length)^2≤2000010000*D^3 := by
    rw [hi]
    nlinarith
  have hb : C*((1+input.length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock RegisteredScanDispatcherCore.program ticks
        (TM2.init (.bank .reader : RegisteredScanDispatcherCore.Slot) input.reverse)+
      (1+output.length)^2)≤(2000010000*C)*D^3 := by
    calc
      _≤C*(2000010000*D^3) := Nat.mul_le_mul_left C hs
      _=_ := by ring
  exact ⟨runs_mono hraw hb hb,rfl⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDispatcher

import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDriverLoopMachine
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDriverLoopStorage
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDriverLoopTrace
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A single finite classical loop reaches the first external event from an
actual reachable running request. Neither its first-event trace nor its byte
bound is supplied to the runtime machine. Quantum actions and physical
measurement feedback remain outside this until-event transaction. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoop
set_option autoImplicit false
open Turing
open RegisteredScanController
export RegisteredScanDriverLoopTrace (FirstEvent)
variable {N : ℕ}

private theorem fee_bound {D B r : ℕ} (hD : 1≤D) (hbound : D≤100*B) (hr : r≤32*D) :
    2000000000*D^3+100*(1+r)^2≤3000000000000000*B^3 := by
  have harg : 1+r≤33*D := by omega
  have hs := Nat.pow_le_pow_left harg 2
  have hD2 : D^2≤D^3 := by nlinarith [Nat.mul_le_mul_left (D^2) hD]
  have hlocal : 2000000000*D^3+100*(1+r)^2≤3000000000*D^3 := by nlinarith
  refine hlocal.trans ?_
  calc
    _≤3000000000*(100*B)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound 3)
    _=_ := by ring

private theorem stop_iteration (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {n steps : ℕ} {ts : List (Task N)} {event : Event N} {next : State N}
    (hex : Execution W ws V steps (initial n) (.running ts))
    (hs : advance W ws V (.running ts) none=.ok (event,next)) (hne : event≠.silent)
    (v : RegisteredScanDriverLoopMachine.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution RegisteredScanDriverLoopMachine.program
      ⟨some (.tick .probe),v,RegisteredScanDriverLoopMachine.readerOnly
        (RegisteredScanConfiguredGate.envelope W ws V (.running ts))⟩
      ⟨none,last,RegisteredScanDriverLoopMachine.replyOnly
        (RegisteredScanDispatcher.reply W ws V event next).reverse⟩
      (3000000000000000*(RegisteredScanDriverLoopStorage.budgetBits W ws V n)^3) ∧
      (RegisteredScanDispatcher.reply W ws V event next).length≤
        3200*RegisteredScanDriverLoopStorage.budgetBits W ws V n := by
  let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running ts)).length
  let B := RegisteredScanDriverLoopStorage.budgetBits W ws V n
  have hD : 1≤D := by dsimp [D]; omega
  have hbound : D≤100*B := RegisteredScanDriverLoopStorage.reachable_bound W ws V n hex
  have hp : tickResult (tick W ws V ts)=(event,next) := Except.ok.inj hs
  obtain ⟨after,hT,hsize⟩ := RegisteredScanDriverLoopMachine.tick_call W ws V hex v
  simp only [hp] at hT hsize
  have hform : ∃ bit payload, RegisteredScanDispatcher.reply W ws V event next=true::bit::payload := by
    cases event with
    | silent => exact False.elim (hne rfl)
    | gate g => exact ⟨false,RegisteredScanEventRecord.bits (.gate g)++
        RegisteredScanConfiguredGate.envelope W ws V next,rfl⟩
    | measure w => exact ⟨false,RegisteredScanEventRecord.bits (.measure w.val)++
        RegisteredScanConfiguredGate.envelope W ws V next,rfl⟩
    | finish => exact ⟨true,RegisteredScanEventRecord.bits .finish++
        RegisteredScanConfiguredGate.envelope W ws V next,rfl⟩
  obtain ⟨bit,payload,hform⟩ := hform
  rw [hform] at hT hsize
  obtain ⟨last,hM⟩ := RegisteredScanDriverLoopMachine.stop_return bit payload after
  have hr : payload.length≤32*D := by
    simp only [List.length_cons] at hsize
    exact (by omega)
  refine ⟨last,?_,?_⟩
  · rw [hform]
    exact (hT.trans hM).mono (fee_bound hD hbound hr)
  · rw [hform]
    change (true::bit::payload).length≤3200*B
    omega

private theorem silent_iteration (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) {n steps : ℕ} {ts tail : List (Task N)}
    (hex : Execution W ws V steps (initial n) (.running ts))
    (hs : advance W ws V (.running ts) none=.ok (.silent,.running tail))
    (v : RegisteredScanDriverLoopMachine.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution RegisteredScanDriverLoopMachine.program
      ⟨some (.tick .probe),v,RegisteredScanDriverLoopMachine.readerOnly
        (RegisteredScanConfiguredGate.envelope W ws V (.running ts))⟩
      ⟨some (.tick .probe),last,RegisteredScanDriverLoopMachine.readerOnly
        (RegisteredScanConfiguredGate.envelope W ws V (.running tail))⟩
      (3000000000000000*(RegisteredScanDriverLoopStorage.budgetBits W ws V n)^3) := by
  let D := 1+(RegisteredScanConfiguredGate.envelope W ws V (.running ts)).length
  let B := RegisteredScanDriverLoopStorage.budgetBits W ws V n
  have hD : 1≤D := by dsimp [D]; omega
  have hbound : D≤100*B := RegisteredScanDriverLoopStorage.reachable_bound W ws V n hex
  have hp : tickResult (tick W ws V ts)=(.silent,.running tail) := Except.ok.inj hs
  obtain ⟨after,hT,hsize⟩ := RegisteredScanDriverLoopMachine.tick_call W ws V hex v
  simp only [hp,RegisteredScanDispatcher.reply] at hT hsize
  obtain ⟨last,hM⟩ := RegisteredScanDriverLoopMachine.silent_return
    (RegisteredScanConfiguredGate.envelope W ws V (.running tail)) after
  have hr : (RegisteredScanConfiguredGate.envelope W ws V (.running tail)).length≤32*D := by
    simp only [List.length_cons] at hsize
    omega
  exact ⟨last,(hT.trans hM).mono (fee_bound hD hbound hr)⟩

/-- A trace is consumed here to prove the actual fixed loop execution; the
public raw theorem below derives that trace from the original running input. -/
theorem complete (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
    {n steps k : ℕ} {ts : List (Task N)} {event : Event N} {next : State N}
    (hex : Execution W ws V steps (initial n) (.running ts))
    (first : FirstEvent W ws V ts k event next) (v : RegisteredScanDriverLoopMachine.Local) :
    ∃ last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution RegisteredScanDriverLoopMachine.program
      ⟨some (.tick .probe),v,RegisteredScanDriverLoopMachine.readerOnly
        (RegisteredScanConfiguredGate.envelope W ws V (.running ts))⟩
      ⟨none,last,RegisteredScanDriverLoopMachine.replyOnly
        (RegisteredScanDispatcher.reply W ws V event next).reverse⟩
      (3000000000000000*k*(RegisteredScanDriverLoopStorage.budgetBits W ws V n)^3) ∧
      (RegisteredScanDispatcher.reply W ws V event next).length≤
        3200*RegisteredScanDriverLoopStorage.budgetBits W ws V n := by
  induction first generalizing steps v with
  | stop hs hne =>
    simpa only [Nat.mul_one] using stop_iteration W ws V hex hs hne v
  | @silent ts tail k event next hs rest ih =>
    obtain ⟨middle,hS⟩ := silent_iteration W ws V hex hs v
    have hreach := RegisteredScanDriverLoopTrace.execution_snoc hex hs
    obtain ⟨last,hR,hsize⟩ := ih hreach middle
    refine ⟨last,?_,hsize⟩
    have hfee : 3000000000000000*(RegisteredScanDriverLoopStorage.budgetBits W ws V n)^3+
        3000000000000000*k*(RegisteredScanDriverLoopStorage.budgetBits W ws V n)^3=
        3000000000000000*(k+1)*(RegisteredScanDriverLoopStorage.budgetBits W ws V n)^3 := by ring
    exact (hS.trans hR).mono (Nat.le_of_eq hfee)


/-- A single finite raw machine reaches the first external event. Its input
contains only the actual running request: the event, trace and byte bounds
are derived in the proof. The numeric call factor k is explicit, since an
empty configuration with a binary count n still takes 4*n+2 calls. -/
theorem raw_loop :
    ∃ (q : ℕ) (M : TM0.Machine Symbol (Fin (q+1))) (C : ℕ), 0<C ∧
      ∀ {N : ℕ} (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode)
        {n steps : ℕ} {ts : List (Task N)},
      Execution W ws V steps (initial n) (.running ts) →
      ∃ (k : ℕ) (event : Event N) (next : State N),
        FirstEvent W ws V ts k event next ∧ 1≤k ∧
        k ≤ stateBudget W ws V (.running ts) ∧ event≠.silent ∧
        Runs M (RegisteredScanConfiguredGate.request W ws V (.running ts))
          (RegisteredScanDispatcher.reply W ws V event next)
          (C*k*(RegisteredScanDriverLoopStorage.budgetBits W ws V n)^3)
          (C*k*(RegisteredScanDriverLoopStorage.budgetBits W ws V n)^3) := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler RegisteredScanDriverLoopMachine.program
    (.bank .reader : RegisteredScanDriverLoopMachine.Slot) (.reply : RegisteredScanDriverLoopMachine.Slot)
  refine ⟨q,M,4000000000000000*C,Nat.mul_pos (by decide) hC,?_⟩
  intro N W ws V n steps ts hex
  obtain ⟨k,event,next,first⟩ := RegisteredScanDriverLoopTrace.exists_first W ws V ts
  have hk := RegisteredScanDriverLoopTrace.positive first
  refine ⟨k,event,next,first,hk,RegisteredScanDriverLoopTrace.budget_bound first,
    RegisteredScanDriverLoopTrace.external first,?_⟩
  obtain ⟨last,⟨ticks,hr,hc⟩,hsize⟩ := complete W ws V hex first default
  let input := RegisteredScanConfiguredGate.request W ws V (.running ts)
  let output := RegisteredScanDispatcher.reply W ws V event next
  let B := RegisteredScanDriverLoopStorage.budgetBits W ws V n
  have hB : 1≤B := RegisteredScanDriverLoopStorage.base_pos W ws V n
  have hB2 : B^2≤B^3 := by nlinarith [Nat.mul_le_mul_left (B^2) hB]
  have hB3 : B^3≤k*B^3 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (B^3) hk
  have hrun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun RegisteredScanDriverLoopMachine.program ticks
      (TM2.init (.bank .reader : RegisteredScanDriverLoopMachine.Slot) input.reverse)=
      some ⟨none,last,Function.update (fun _ => []) (.reply : RegisteredScanDriverLoopMachine.Slot) output.reverse⟩ := by
    dsimp only [input,RegisteredScanConfiguredGate.request]
    rw [List.reverse_reverse,RegisteredScanDriverLoopMachine.init_eq,
      ← RegisteredScanDispatcherCore.replyOnly_eq]
    exact hr
  have hraw := hM input output ticks last hrun
  have hi : 1+input.length≤100*B := by
    have hb := RegisteredScanDriverLoopStorage.reachable_bound W ws V n hex
    simpa only [input,RegisteredScanConfiguredGate.request,List.length_reverse] using hb
  have ho : 1+output.length≤3201*B := by
    change output.length≤3200*B at hsize
    omega
  have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock RegisteredScanDriverLoopMachine.program ticks
      (TM2.init (.bank .reader : RegisteredScanDriverLoopMachine.Slot) input.reverse)≤
        3000000000000000*k*B^3 := by
    dsimp only [input,RegisteredScanConfiguredGate.request]
    rw [List.reverse_reverse,RegisteredScanDriverLoopMachine.init_eq]
    exact hc
  have hi2 := Nat.pow_le_pow_left hi 2
  have ho2 := Nat.pow_le_pow_left ho 2
  have hsmall : (1+input.length)^2+(1+output.length)^2≤100000000*B^3 := by nlinarith
  have hs : (1+input.length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock RegisteredScanDriverLoopMachine.program ticks
        (TM2.init (.bank .reader : RegisteredScanDriverLoopMachine.Slot) input.reverse)+
      (1+output.length)^2≤4000000000000000*k*B^3 := by nlinarith
  have hb : C*((1+input.length)^2+
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock RegisteredScanDriverLoopMachine.program ticks
        (TM2.init (.bank .reader : RegisteredScanDriverLoopMachine.Slot) input.reverse)+
      (1+output.length)^2)≤(4000000000000000*C)*k*B^3 := by
    calc
      _≤C*(4000000000000000*k*B^3) := Nat.mul_le_mul_left C hs
      _=_ := by ring
  exact runs_mono hraw hb hb

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoop

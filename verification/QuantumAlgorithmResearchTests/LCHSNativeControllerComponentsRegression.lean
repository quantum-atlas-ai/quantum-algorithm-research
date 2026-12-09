import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSamplingExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerDispatch
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Independent component consumers. These tests do not assert the frozen
G110 capped-controller specification or its original-input composition.
Both expected propositions spell out actual execution and resource conclusions;
neither a model alias nor a caller-supplied run is used. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

namespace Qatlib.Tests.NativeControllerComponents
open Matrix Turing
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController


open scoped Classical BigOperators

/-- The five good-path fields are stated independently of SamplingPathGood.
Every continuation uses that very path's elapsed time and receipt. -/
def SamplingExpected : Prop :=
  ∀ (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ) (w : ℕ) (v : Local)
    (S : Store) (X : Operator (HybridController.Dimension n)),
    S .window=w.bits → S .coinCount=[] → S .copyTemporary=[] →
    S .counterTemporary=[] → SamplingFresh S →
    ∃ (u : Local) (paths : NativeController.Bits → Bool → SamplerTree.Leaf n),
      (∀ bits ∈ SamplerTree.histories w,∀ active,
        (paths bits active).receipt.last=
          samplingPackConfig u (Function.update S .coinCount w.bits) X bits active ∧
        (paths bits active).receipt.charge.public=⟨w+1,0,0,0,0⟩ ∧
        SamplerTree.coinHistory (paths bits active).receipt.events=bits++[active] ∧
        (paths bits active).elapsed ≤ samplingExecutionBudget w ∧
        (paths bits active).receipt.charge.classical ≤ samplingExecutionBudget w) ∧
      ∀ fuel : ℕ,samplingExecutionBudget w ≤ fuel →
      HybridController.run lowered B fuel
        (samplerConfig (.copy .coinCount none) v S X)=
        (SamplerTree.histories w).flatMap (fun bits =>
          [false,true].flatMap (fun active =>
            (HybridController.run lowered B (fuel-(paths bits active).elapsed)
              (paths bits active).receipt.last).map
                (HybridController.Frontier.appendReceipt (paths bits active).receipt)))

theorem sampling_expected : SamplingExpected := by
  intro n B w v S X hw hc ht hct hs
  obtain ⟨u,paths,hgood,hRun⟩ := sampling_execution B w v S X hw hc ht hct hs
  refine ⟨u,paths,?_,hRun⟩
  intro bits hbits active
  have h := hgood bits hbits active
  exact ⟨h.last_eq,h.public_eq,h.coins_eq,h.elapsed_le,h.classical_le⟩

/-- This is the complete actual-store dispatcher result, including its paid
done-to-label0 transition. Quantum output uses the chronological CP fold;
ordinary forward and backward calls remain separate public counters. -/
def DispatchExpected : Prop :=
  ∀ (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ) (saved : DispatchStore)
    (ops : List NativeWord.Opcode) (v : Local)
    (X : Operator (HybridController.Dimension n)),
    (∀ k : NativeDispatch.Bank,saved (dispatchCode k)=
      NativeDispatch.bodyStore (natBits n++(NativeWord.encodeBlock ops++natBits 0)).reverse
        n.bits [] [] [] (fun i => saved (.operand i)) k) →
    let bytes := natBits n++(NativeWord.encodeBlock ops++natBits 0)
    let W := 1+bytes.length+NativeDispatch.portsTicks (fun i => saved (.operand i))
    ∃ (ticks : ℕ) (u : Local) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      0<ticks ∧ ticks ≤ 64*W ∧
      charge.public=
        ⟨0,NativeInitialized.forwardCalls (ops.map (NativeWord.denoteOpcode n)),
          NativeInitialized.backwardCalls (ops.map (NativeWord.denoteOpcode n)),
          adjointGateCount (ops.map (NativeWord.denoteOpcode n)),0⟩ ∧
      HybridController.requestRecords events=ops ∧
      HybridController.run lowered B (ticks+1)
        (dispatchActualConfiguration n (.dispatch (.boot .emit)) v saved X)=
        [⟨dispatchActualConfiguration n .label0 u (dispatchClearedStore saved)
          (NativeInitialized.cpFold n B (ops.map (NativeWord.denoteOpcode n)) X),
          charge,events⟩] ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,NativeDispatch.bodyStore bytes.reverse n.bits [] [] []
          (fun i => saved (.operand i))⟩=
        some ⟨some .done,u,NativeDispatch.bodyStore bytes.reverse n.bits [] [] [] (fun _ => [])⟩ ∧
      charge.classical=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,NativeDispatch.bodyStore bytes.reverse n.bits [] [] []
          (fun i => saved (.operand i))⟩+1 ∧
      charge.classical ≤ NativeDispatch.dispatchResourceCoefficient
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram)
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor NativeDispatch.paidProgram)*W^2+1 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,NativeDispatch.bodyStore bytes.reverse n.bits [] [] []
          (fun i => saved (.operand i))⟩ ≤
          (1+64*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram)*W ∧
      (NativeWord.Legal n ops → HybridController.legalEvents n events) ∧
      (∀ b,(∀ i,b≠.operand i) → dispatchClearedStore saved b=saved b) ∧
      HybridController.storedBits
        (dispatchActualConfiguration n .label0 u (dispatchClearedStore saved)
          (NativeInitialized.cpFold n B (ops.map (NativeWord.denoteOpcode n)) X)).classical ≤
        HybridController.storedBits
          (dispatchActualConfiguration n (.dispatch (.boot .emit)) v saved X).classical ∧
      (∀ i : Fin 5,dispatchClearedStore saved (.operand i)=[])

theorem dispatch_expected : DispatchExpected := by
  intro n B saved ops v X hSelected
  obtain ⟨ticks,u,charge,events,ht,hTicks,hPublic,hTrace,hRun,hPaid,hClock,
    hBound,hHeight,hLegal,hOutside,hStored⟩ :=
    dispatch_from_actual_store n B saved ops v X hSelected
  refine ⟨ticks,u,charge,events,ht,hTicks,?_,hTrace,?_,hPaid,hClock,hBound,
    hHeight,hLegal,hOutside,?_,?_⟩
  · exact hPublic.trans (NativeDispatch.wordPublicCharge_counts n ops)
  · simpa only [NativeDispatch.wordAction_eq_cpFold] using hRun
  · simpa only [NativeDispatch.wordAction_eq_cpFold] using hStored
  · intro i
    rfl

/-- Even a zero-width window still executes its two genuine active-coin
branches. The paths need not have the same elapsed time. -/
theorem zero_width_sampling (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (hw : S .window=[]) (hc : S .coinCount=[]) (ht : S .copyTemporary=[])
    (hct : S .counterTemporary=[]) (hs : SamplingFresh S) :
    ∃ (u : Local) (paths : Bool → SamplerTree.Leaf n),
      (∀ active,
        (paths active).receipt.last=
          samplingPackConfig u (Function.update S .coinCount []) X [] active ∧
        (paths active).receipt.charge.public=⟨1,0,0,0,0⟩ ∧
        SamplerTree.coinHistory (paths active).receipt.events=[active] ∧
        (paths active).elapsed ≤ samplingExecutionBudget 0 ∧
        (paths active).receipt.charge.classical ≤ samplingExecutionBudget 0) ∧
      ∀ fuel : ℕ,samplingExecutionBudget 0 ≤ fuel →
      HybridController.run lowered B fuel
        (samplerConfig (.copy .coinCount none) v S X)=
        (HybridController.run lowered B (fuel-(paths false).elapsed)
          (paths false).receipt.last).map
            (HybridController.Frontier.appendReceipt (paths false).receipt)++
        (HybridController.run lowered B (fuel-(paths true).elapsed)
          (paths true).receipt.last).map
            (HybridController.Frontier.appendReceipt (paths true).receipt) := by
  obtain ⟨u,paths,hgood,hRun⟩ := sampling_expected n B 0 v S X
    (by simpa only [Nat.zero_bits] using hw) hc ht hct hs
  refine ⟨u,paths [],?_,?_⟩
  · intro active
    simpa only [Nat.zero_bits,Nat.zero_add,List.nil_append] using
      hgood [] (by simp only [SamplerTree.histories,List.mem_singleton]) active
  · intro fuel hFuel
    simpa only [SamplerTree.histories,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      hRun fuel hFuel

/-- Direct hardware-step regression: probability zero does not delete either
coin branch or its public receipt. -/
theorem zero_operator_retains_coin_leaves (n : ℕ)
    (B : Matrix (Reg n) (Reg n) ℂ) (v : Local) (S : Store) :
    let X : Operator (HybridController.Dimension n) := 0
    let leaves := HybridController.step lowered B (samplerConfig .activeCoin v S X)
    leaves.length=2 ∧
    (leaves.map (fun e => e.events))=[[.coin false],[.coin true]] ∧
    (leaves.map (fun e => e.last.quantum))=[0,0] ∧
    (leaves.map (fun e => e.charge.public))=[⟨1,0,0,0,0⟩,⟨1,0,0,0,0⟩] := by
  dsimp only
  rw [sampler_active_coin]
  simp [samplerCoinReceipt,samplerConfig,HybridController.Charge.public]

/-- This fixture mixes arities 5,2,4,0,1 and both ordinary query polarities.
Its rotation data stay unreduced; zero-valued fields are actual fields. -/
def mixedOps : List NativeWord.Opcode :=
  [.rotation 0 6 8 10 false,.cx 0 2,.phase 0 1 2 true,
    .forward,.mark,.backward,.h 0]

def dirtyPorts : Fin 5 → NativeController.Bits :=
  ![[true,false,true],[],[false],[true,true],[]]

/-- A concrete incoming store, with a protected nonempty raw snapshot.
The controller must clear these old operands by executing its actual table. -/
def mixedIncoming : DispatchStore
  | .chronology .output => (NativeWord.encode 1 mixedOps).reverse
  | .dimension => (1 : ℕ).bits
  | .operand i => dirtyPorts i
  | .rawSnapshot => [true,false,false,true]
  | _ => []

theorem mixed_incoming_selected :
    ∀ k : NativeDispatch.Bank,mixedIncoming (dispatchCode k)=
      NativeDispatch.bodyStore
        (natBits 1++(NativeWord.encodeBlock mixedOps++natBits 0)).reverse
        (1 : ℕ).bits [] [] [] (fun i => mixedIncoming (.operand i)) k := by
  intro k
  cases k <;> simp [mixedIncoming,dispatchCode,NativeDispatch.bodyStore,
    NativeWord.encode,NativeWord.header,List.append_assoc]

theorem mixed_legal : NativeWord.Legal 1 mixedOps := by
  intro op hop
  simp only [mixedOps,List.mem_cons,List.not_mem_nil,or_false] at hop
  rcases hop with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [NativeWord.Opcode.Legal]

theorem mixed_public : NativeDispatch.wordPublicCharge mixedOps=⟨0,1,1,5,0⟩ := by
  rfl

/-- One actual run witnesses the mixed request trace, quantum fold, query
ledger, exact shadow price plus the paid return, port cleanup and protection.
The unknown preparation matrix B is arbitrary; it is not encoded as a gate. -/
theorem mixed_actual_consumer (B : Matrix (Reg 1) (Reg 1) ℂ) (v : Local)
    (X : Operator (HybridController.Dimension 1)) :
    let bytes := natBits 1++(NativeWord.encodeBlock mixedOps++natBits 0)
    let W := 1+bytes.length+NativeDispatch.portsTicks dirtyPorts
    ∃ (ticks : ℕ) (u : Local) (charge : HybridController.Charge)
      (events : List HybridController.Event),
      0<ticks ∧ ticks ≤ 64*W ∧ charge.public=⟨0,1,1,5,0⟩ ∧
      HybridController.requestRecords events=mixedOps ∧
      HybridController.run lowered B (ticks+1)
        (dispatchActualConfiguration 1 (.dispatch (.boot .emit)) v mixedIncoming X)=
        [⟨dispatchActualConfiguration 1 .label0 u (dispatchClearedStore mixedIncoming)
          (NativeInitialized.cpFold 1 B (mixedOps.map (NativeWord.denoteOpcode 1)) X),
          charge,events⟩] ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,
          NativeDispatch.bodyStore bytes.reverse (1 : ℕ).bits [] [] [] dirtyPorts⟩=
        some ⟨some .done,u,
          NativeDispatch.bodyStore bytes.reverse (1 : ℕ).bits [] [] [] (fun _ => [])⟩ ∧
      charge.classical=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,
          NativeDispatch.bodyStore bytes.reverse (1 : ℕ).bits [] [] [] dirtyPorts⟩+1 ∧
      charge.classical ≤ NativeDispatch.dispatchResourceCoefficient
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram)
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.sweepFactor NativeDispatch.paidProgram)*W^2+1 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight NativeDispatch.paidProgram ticks
        ⟨some (.boot .emit),v,
          NativeDispatch.bodyStore bytes.reverse (1 : ℕ).bits [] [] [] dirtyPorts⟩ ≤
          (1+64*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.programNodes NativeDispatch.paidProgram)*W ∧
      HybridController.legalEvents 1 events ∧
      (∀ i : Fin 5,dispatchClearedStore mixedIncoming (.operand i)=[]) ∧
      dispatchClearedStore mixedIncoming .rawSnapshot=[true,false,false,true] ∧
      HybridController.storedBits
        (dispatchActualConfiguration 1 .label0 u (dispatchClearedStore mixedIncoming)
          (NativeInitialized.cpFold 1 B (mixedOps.map (NativeWord.denoteOpcode 1)) X)).classical ≤
        HybridController.storedBits
          (dispatchActualConfiguration 1 (.dispatch (.boot .emit)) v mixedIncoming X).classical := by
  obtain ⟨ticks,u,charge,events,ht,hTicks,hPublic,hTrace,hRun,hPaid,hClock,
    hBound,hHeight,hLegal,_,hStored⟩ :=
    dispatch_from_actual_store 1 B mixedIncoming mixedOps v X mixed_incoming_selected
  have hPorts : (fun i => mixedIncoming (.operand i))=dirtyPorts := rfl
  rw [hPorts] at hPaid hClock hBound hHeight hTicks
  refine ⟨ticks,u,charge,events,ht,hTicks,hPublic.trans mixed_public,hTrace,?_,
    hPaid,hClock,hBound,hHeight,hLegal mixed_legal,?_,rfl,?_⟩
  · simpa only [NativeDispatch.wordAction_eq_cpFold] using hRun
  · intro i
    rfl
  · simpa only [NativeDispatch.wordAction_eq_cpFold] using hStored

#print axioms sampling_expected
#print axioms dispatch_expected
#print axioms zero_width_sampling
#print axioms zero_operator_retains_coin_leaves
#print axioms mixed_actual_consumer

end Qatlib.Tests.NativeControllerComponents

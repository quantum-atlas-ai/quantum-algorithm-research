import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTerminal
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerRetryPositive
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerFrontier
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! The two failure exits are actual controller trajectories. A last failure
really clears every classical bank and halts, keeping its failed quantum
operator. A positive remaining count instead resumes the live trial entry.
No extra reset is inserted on the last failure. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Frontier

theorem stopped_singleton_continuation {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ) (c : Configuration pc bankCount n)
    (receipt : Execution pc bankCount n) (hRun : HybridController.run P B ticks c=[receipt])
    (hStopped : receipt.last.stop≠.running) :
    ∀ fuel : ℕ,ticks ≤ fuel → HybridController.run P B fuel c=[receipt] := by
  intro fuel hFuel
  conv_lhs => rw [show fuel=ticks+(fuel-ticks) by omega]
  rw [HybridController.run_add,hRun]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [HybridController.run_stopped P B (fuel-ticks) receipt.last hStopped]
  change [appendReceipt receipt (emptyReceipt receipt.last)]=[receipt]
  rw [appendReceipt_empty_right]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Frontier

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialDecision
open Matrix Turing

open scoped Classical

abbrev Receipt (n : ℕ) := SamplerTree.Receipt n

theorem terminal_continuation {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (accepted : Bool) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    ∃ (ticks : ℕ) (u : Local) (price : ℕ),
      ticks ≤ price ∧ price ≤ terminalPrefixCost S finalCleanup.length ∧
      ∀ fuel : ℕ,terminalPrefixCost S finalCleanup.length+1 ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig (terminalEntry accepted) v S X)=
        [⟨terminalHaltConfiguration accepted u (fun _ => []) X,
          {classical := price+1},List.replicate ticks .classical++[.halt accepted]⟩] := by
  obtain ⟨ticks,u,price,ht,hp,hr⟩ := terminal_execution_with_clock B accepted v S X
  refine ⟨ticks,u,price,ht,hp,?_⟩
  intro fuel hf
  apply HybridController.Frontier.stopped_singleton_continuation lowered B (ticks+1) _ _ hr
    (by change (if accepted then HybridController.Stop.success else .failure)≠.running
        cases accepted <;> decide) fuel
  omega

def retryCost (input : Bits) (count : ℕ) : ℕ :=
  110*(1+input.length)^2+(2*count.bits.length+3)

/-- The actual normalized positive-count path reaches dirty trial cleanup.
All its events are paid classical steps and its operator is unchanged. -/
theorem retry_continuation {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (input : Bits) (count : ℕ) (hs : S .remaining=input)
    (ht : S .counterTemporary=[]) (htrim : S .trim=[])
    (hcount : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=count+1) (hc : 0<count) :
    ∃ (u : Local) (ticks : ℕ) (price : ℕ),
      ticks ≤ price ∧ price ≤ retryCost input count ∧
      ∀ fuel : ℕ,retryCost input count ≤ fuel →
      HybridController.run lowered B fuel
        (samplerConfig (.decrement .remaining .borrow) v S X)=
        (HybridController.run lowered B (fuel-ticks)
          (samplerConfig trialEntry u (Function.update S .remaining count.bits) X)).map
            (HybridController.Frontier.appendReceipt
              (HybridController.classicalReceipt
                (lowerSourceConfig trialEntry u (Function.update S .remaining count.bits))
                X ticks price)) := by
  obtain ⟨u,ticks,hr,hprice⟩ := remaining_retry_execution v S input count hs ht htrim hcount hc
  let price := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
    (sourceConfig (.decrement .remaining .borrow) v S)
  have htime : ticks ≤ price := sampler_ticks_le_clock ticks _ _ hr
  refine ⟨u,ticks,price,htime,hprice,?_⟩
  intro fuel hf
  exact sampler_classical_continue B ticks fuel (.decrement .remaining .borrow) trialEntry
    v u S (Function.update S .remaining count.bits) X hr (htime.trans (hprice.trans hf))

def lastFailureCost (S : Store) (input : Bits) : ℕ :=
  110*(1+input.length)^2+3+
    terminalPrefixCost (Function.update S .remaining []) finalCleanup.length+1

/-- The real last decrement, real zero test, all-bank drains and halt compose
on one path. Every amount of later fuel returns the SAME true failure leaf.
This is the base case needed by the complete capped-loop induction. -/
theorem last_failure_halt {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (input : Bits) (hs : S .remaining=input) (ht : S .counterTemporary=[])
    (htrim : S .trim=[]) (hcount : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=1) :
    ∃ (ticks : ℕ) (u : Local) (price : ℕ),
      ticks ≤ price ∧ price ≤ lastFailureCost S input ∧
      ∀ fuel : ℕ,lastFailureCost S input ≤ fuel →
      HybridController.run lowered B fuel
        (samplerConfig (.decrement .remaining .borrow) v S X)=
        [⟨terminalHaltConfiguration false u (fun _ => []) X,
          {classical := price},List.replicate (ticks-1) .classical++[.halt false]⟩] := by
  obtain ⟨ticks,hsource,hprice⟩ := remaining_last_failure v S input hs ht htrim hcount
  let u := putIO (putCounter v (true,none)) none
  let S' := Function.update S .remaining []
  let firstPrice := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
    (sourceConfig (.decrement .remaining .borrow) v S)
  have hfirstTicks : ticks ≤ firstPrice := sampler_ticks_le_clock ticks _ _ hsource
  have hfirst := sampler_classical_exact B ticks (.decrement .remaining .borrow)
    (terminalEntry false) v u S S' X hsource
  obtain ⟨lastTicks,z,lastPrice,hlt,hlp,hlrun⟩ := terminal_execution_with_clock B false u S' X
  let totalTicks := ticks+(lastTicks+1)
  let totalPrice := firstPrice+(lastPrice+1)
  let receipt : Receipt n :=
    ⟨terminalHaltConfiguration false z (fun _ => []) X,
      {classical := totalPrice},List.replicate (totalTicks-1) .classical++[.halt false]⟩
  have hwhole : HybridController.run lowered B totalTicks
      (samplerConfig (.decrement .remaining .borrow) v S X)=[receipt] := by
    rw [HybridController.run_add,hfirst]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change (HybridController.run lowered B (lastTicks+1)
      (samplerConfig (terminalEntry false) u S' X)).map _=_
    rw [hlrun]
    simp only [List.map_cons,List.map_nil]
    have he : totalTicks-1=ticks+lastTicks := by dsimp only [totalTicks];omega
    simp only [receipt,HybridController.classicalReceipt,HybridController.Charge.add,
      totalPrice,he,List.replicate_add,List.append_assoc]
    rfl
  have hcost : totalPrice ≤ lastFailureCost S input := by
    change firstPrice+(lastPrice+1) ≤
      110*(1+input.length)^2+3+terminalPrefixCost S' finalCleanup.length+1
    omega
  have hticks : totalTicks ≤ totalPrice := Nat.add_le_add hfirstTicks (Nat.succ_le_succ hlt)
  refine ⟨totalTicks,z,totalPrice,hticks,hcost,?_⟩
  intro fuel hf
  exact HybridController.Frontier.stopped_singleton_continuation lowered B totalTicks _ receipt
    hwhole (by change HybridController.Stop.failure≠.running;decide) fuel
      (hticks.trans (hcost.trans hf))

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialDecision

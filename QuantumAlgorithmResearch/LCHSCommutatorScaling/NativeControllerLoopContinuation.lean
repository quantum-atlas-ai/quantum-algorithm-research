import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTermination
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialDecision
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialBoundary
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Papers.QAOAScaling23.BudgetPrefix.Executor
open Qatlib.Papers.QAOAScaling23.BudgetPrefix
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! The actual end-of-trial continuation needed by capped-loop induction.
Every terminal path really clears all banks and halts. The induction premise
is only on the smaller remaining count at its actual dirty-entry store.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Frontier

theorem stabilizes_of_continuation {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (Q : Configuration pc bankCount n → Prop)
    (c d : Configuration pc bankCount n) (paid : Execution pc bankCount n) (ticks T : ℕ)
    (hTicks : ticks ≤ T)
    (hRun : ∀ fuel : ℕ,T ≤ fuel → HybridController.run P B fuel c=
      (HybridController.run P B (fuel-ticks) d).map (appendReceipt paid))
    (hNext : Stabilizes P B Q d) : Stabilizes P B Q c := by
  obtain ⟨U,receipts,hStable,hGood⟩ := hNext
  refine ⟨T+U,receipts.map (appendReceipt paid),?_,?_⟩
  · intro fuel hf
    rw [hRun fuel (by omega),hStable (fuel-ticks) (by omega)]
  · intro e he
    obtain ⟨rest,hrest,rfl⟩ := List.mem_map.mp he
    exact hGood rest hrest

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Frontier

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.LoopContinuation
open Matrix Turing

open scoped Classical

def Finished {n : ℕ}
    (c : HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n) : Prop :=
  (c.stop=.success ∨ c.stop=.failure) ∧ ∀ bank,c.classical.stk bank=[]

theorem terminal_finished {n : ℕ} (accepted : Bool) (v : Local)
    (X : Operator (HybridController.Dimension n)) :
    Finished (terminalHaltConfiguration accepted v (fun _ => []) X) := by
  constructor
  · change (if accepted then HybridController.Stop.success else .failure)=.success ∨
      (if accepted then HybridController.Stop.success else .failure)=.failure
    cases accepted <;> simp
  · intro bank
    rfl

theorem terminal_stabilizes {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (accepted : Bool) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.Frontier.Stabilizes lowered B Finished
      (samplerConfig (terminalEntry accepted) v S X) := by
  obtain ⟨ticks,u,price,_ht,_hp,hRun⟩ := TrialDecision.terminal_continuation B accepted v S X
  refine ⟨terminalPrefixCost S finalCleanup.length+1,_,hRun,?_⟩
  intro e he
  have heq := List.mem_singleton.mp he
  subst e
  exact terminal_finished accepted u X

theorem last_failure_stabilizes {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (input : Bits) (hs : S .remaining=input) (ht : S .counterTemporary=[])
    (htrim : S .trim=[]) (hcount : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=1) :
    HybridController.Frontier.Stabilizes lowered B Finished
      (samplerConfig (.decrement .remaining .borrow) v S X) := by
  obtain ⟨ticks,u,price,_ht,_hp,hRun⟩ := TrialDecision.last_failure_halt B v S X input hs ht htrim hcount
  refine ⟨TrialDecision.lastFailureCost S input,_,hRun,?_⟩
  intro e he
  have heq := List.mem_singleton.mp he
  subst e
  exact terminal_finished false u X

/-- Internal capped-loop induction step after the actual four-leaf readout.
The original cap stays fixed; only the actual decrement changes remaining.
An accepted branch and the LAST failed branch have no recursive premise.
-/
theorem after_trial_stabilizes {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (bits : Bits) (active : Bool) (raw chronological : Bits)
    (fields : Fin 5 → Bits) (w cap left : ℕ) (z : FineLabel.Outcome)
    (hFresh : TrialWord.WorkFresh S) (hTrim : S .trim=[])
    (hEntry : TrialReentry.DirtyTrial S fields w cap (left+1) n)
    (hNext : 0<left → ∀ u : Local,
      HybridController.Frontier.Stabilizes lowered B Finished
        (samplerConfig trialEntry u
          (TrialBoundary.afterRemaining S bits active raw chronological left) X)) :
    HybridController.Frontier.Stabilizes lowered B Finished
      (samplerConfig (if FineLabel.accept z then terminalEntry true else .decrement .remaining .borrow)
        v (TrialBoundary.afterTrial S bits active raw chronological) X) := by
  by_cases hz : FineLabel.accept z
  · rw [if_pos hz]
    exact terminal_stabilizes B true v _ X
  · rw [if_neg hz]
    let after := TrialBoundary.afterTrial S bits active raw chronological
    have hcounter : after .counterTemporary=[] :=
      (TrialBoundary.protected_outside S bits active raw chronological hFresh .counterTemporary
        (by decide)).trans (hEntry .counterTemporary (by decide))
    have htrim : after .trim=[] :=
      (TrialBoundary.trim_preserved S bits active raw chronological).trans hTrim
    have hcount : after .remaining=(left+1).bits :=
      (TrialBoundary.remaining_preserved S bits active raw chronological hFresh).trans
        ((hEntry .remaining (by decide)).trans (TrialReentry.retry_remaining fields w cap (left+1) n))
    by_cases hzero : left=0
    · subst left
      exact last_failure_stabilizes B v after X (1 : ℕ).bits hcount hcounter htrim
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits 1)
    · have hpositive : 0<left := by omega
      obtain ⟨u,ticks,price,ht,hp,hRun⟩ := TrialDecision.retry_continuation B v after X
        (left+1).bits left hcount hcounter htrim
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits (left+1)) hpositive
      exact HybridController.Frontier.stabilizes_of_continuation lowered B Finished
        (samplerConfig (.decrement .remaining .borrow) v after X)
        (samplerConfig trialEntry u (Function.update after .remaining left.bits) X)
        (HybridController.classicalReceipt
          (lowerSourceConfig trialEntry u (Function.update after .remaining left.bits)) X ticks price)
        ticks (TrialDecision.retryCost (left+1).bits left) (ht.trans hp) hRun (hNext hpositive u)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.LoopContinuation

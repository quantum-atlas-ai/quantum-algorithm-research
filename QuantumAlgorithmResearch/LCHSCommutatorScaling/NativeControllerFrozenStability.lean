import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerReceiptTermination
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Papers.QAOAScaling23.BudgetPrefix.Executor
open Qatlib.Papers.QAOAScaling23.BudgetPrefix
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Transport eventual receipt properties back to a prescribed real fuel.
Only already stopped actual leaves permit zero-charge padding. The finite
maximum is a comparison point, not a larger promised complexity constant. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Frontier.FrozenStability
open scoped Classical

theorem run_stable_of_stopped {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (fuel : ℕ) (c : Configuration pc bankCount n)
    (hStopped : ∀ e∈HybridController.run P B fuel c,e.last.stop≠.running) :
    ∀ later : ℕ,fuel≤later → HybridController.run P B later c=HybridController.run P B fuel c := by
  intro later hLater
  conv_lhs => rw [show later=fuel+(later-fuel) by omega]
  rw [HybridController.run_add]
  change (HybridController.run P B fuel c).flatMap (fun e =>
    (HybridController.run P B (later-fuel) e.last).map (appendReceipt e))=_
  calc
    _ = (HybridController.run P B fuel c).flatMap (fun e => [e]) := by
      apply List.flatMap_congr
      intro e he
      rw [HybridController.run_stopped P B (later-fuel) e.last (hStopped e he)]
      change [appendReceipt e (emptyReceipt e.last)]=[e]
      rw [appendReceipt_empty_right]
    _ = _ := by simp

theorem eventual_list_at_stopped_fuel {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (fuel budget : ℕ)
    (c : Configuration pc bankCount n) (receipts : List (Execution pc bankCount n))
    (hStable : ∀ later : ℕ,budget≤later → HybridController.run P B later c=receipts)
    (hStopped : ∀ e∈HybridController.run P B fuel c,e.last.stop≠.running) :
    HybridController.run P B fuel c=receipts := by
  let later := max fuel budget
  exact (run_stable_of_stopped P B fuel c hStopped later (Nat.le_max_left ..)).symm.trans
    (hStable later (Nat.le_max_right ..))

theorem eventual_property_at_stopped_fuel {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (fuel : ℕ) (c : Configuration pc bankCount n)
    (Q : Execution pc bankCount n → Prop)
    (hEventual : ReceiptTermination.Stabilizes P B Q c)
    (hStopped : ∀ e∈HybridController.run P B fuel c,e.last.stop≠.running) :
    ∀ e∈HybridController.run P B fuel c,Q e := by
  obtain ⟨budget,receipts,hStable,hGood⟩ := hEventual
  rw [eventual_list_at_stopped_fuel P B fuel budget c receipts hStable hStopped]
  exact hGood

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Frontier.FrozenStability

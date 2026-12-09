import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerContinuation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Papers.QAOAScaling23.BudgetPrefix.Executor
open Qatlib.Papers.QAOAScaling23.BudgetPrefix
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Finite composition of actual, eventually completed continuation trees.
The intermediate frontier remains live. A uniform continuation bound is
chosen only from already proved eventual runs of its finitely many leaves;
this does not install waiting or a stopping oracle in the machine. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Frontier.ReceiptTermination
open scoped Classical

def Stabilizes {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (Q : Execution pc bankCount n → Prop)
    (c : Configuration pc bankCount n) : Prop :=
  ∃ (budget : ℕ) (receipts : List (Execution pc bankCount n)),
    (∀ fuel : ℕ,budget ≤ fuel → HybridController.run P B fuel c=receipts) ∧
      ∀ e∈receipts,Q e

theorem uniform_stabilization {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (Q : Execution pc bankCount n → Prop)
    (leaves : List (Leaf pc bankCount n))
    (hRest : ∀ u∈leaves,Stabilizes P B (fun e => Q (appendReceipt u.receipt e)) u.receipt.last) :
    ∃ budget : ℕ,∀ u∈leaves,
      (∀ fuel : ℕ,budget ≤ fuel → HybridController.run P B fuel u.receipt.last=
        HybridController.run P B budget u.receipt.last) ∧
      ∀ e∈HybridController.run P B budget u.receipt.last,Q (appendReceipt u.receipt e) := by
  induction leaves with
  | nil => exact ⟨0,by simp⟩
  | cons first leaves ih =>
    obtain ⟨firstBudget,firstReceipts,hFirst,hFirstGood⟩ :=
      hRest first (List.mem_cons_self ..)
    obtain ⟨tailBudget,hTail⟩ := ih (fun u hu => hRest u (List.mem_cons_of_mem first hu))
    let budget := max firstBudget tailBudget
    have hb0 : firstBudget ≤ budget := Nat.le_max_left _ _
    have hb1 : tailBudget ≤ budget := Nat.le_max_right _ _
    refine ⟨budget,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · constructor
      · intro fuel hf
        exact (hFirst fuel (hb0.trans hf)).trans (hFirst budget hb0).symm
      · rw [hFirst budget hb0]
        exact hFirstGood
    · obtain ⟨hStable,hGood⟩ := hTail u hu
      constructor
      · intro fuel hf
        exact (hStable fuel (hb1.trans hf)).trans (hStable budget hb1).symm
      · rw [hStable budget hb1]
        exact hGood

/-- A real live frontier may be followed by different completed runs with
different bounds. Finite uniformization is an observer proof only. All
receipts and event prefixes are retained in the final flatMap, without
filtering impossible quantum branches. -/
theorem finish_frontier {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (Q : Execution pc bankCount n → Prop)
    (c : Configuration pc bankCount n) (leaves : List (Leaf pc bankCount n)) (T : ℕ)
    (hElapsed : ∀ u∈leaves,u.elapsed ≤ T)
    (hFirst : ∀ fuel : ℕ,T ≤ fuel → HybridController.run P B fuel c=
      leaves.flatMap (resume P B fuel))
    (hRest : ∀ u∈leaves,Stabilizes P B (fun e => Q (appendReceipt u.receipt e)) u.receipt.last) :
    Stabilizes P B Q c := by
  obtain ⟨U,hUniform⟩ := uniform_stabilization P B Q leaves hRest
  let receipts := leaves.flatMap fun u =>
    (HybridController.run P B U u.receipt.last).map (appendReceipt u.receipt)
  refine ⟨T+U,receipts,?_,?_⟩
  · intro fuel hf
    rw [hFirst fuel (by omega)]
    apply List.flatMap_congr
    intro u hu
    have ht := hElapsed u hu
    have hroom : U ≤ fuel-u.elapsed := by omega
    change (HybridController.run P B (fuel-u.elapsed) u.receipt.last).map
      (appendReceipt u.receipt)=_
    rw [(hUniform u hu).1 (fuel-u.elapsed) hroom]
  · intro e he
    obtain ⟨u,hu,he⟩ := List.mem_flatMap.mp he
    obtain ⟨rest,hrest,rfl⟩ := List.mem_map.mp he
    exact (hUniform u hu).2 rest hrest

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Frontier.ReceiptTermination

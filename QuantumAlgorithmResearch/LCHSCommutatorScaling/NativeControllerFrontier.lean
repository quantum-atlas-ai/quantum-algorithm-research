import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerExecution
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Proof-only bounded first-hit trees for the fixed interactive semantics.
Every edge is the actual HybridController.step, with its complete multiplicity,
unnormalized operator, charges and events. A hit is not a machine halt. The
resumption theorem therefore uses each leaf's own remaining number of ticks.
No tree, elapsed counter, stopping predicate or evaluator is a program register.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Frontier

def emptyReceipt {pc bankCount n : ℕ} (c : Configuration pc bankCount n) :
    Execution pc bankCount n := ⟨c,{},[]⟩

def appendReceipt {pc bankCount n : ℕ} (a b : Execution pc bankCount n) :
    Execution pc bankCount n :=
  ⟨b.last,a.charge.add b.charge,a.events++b.events⟩

theorem emptyReceipt_last {pc bankCount n : ℕ} (c : Configuration pc bankCount n) :
    (emptyReceipt c).last=c := rfl

theorem appendReceipt_last {pc bankCount n : ℕ} (a b : Execution pc bankCount n) :
    (appendReceipt a b).last=b.last := rfl

theorem appendReceipt_assoc {pc bankCount n : ℕ} (a b c : Execution pc bankCount n) :
    appendReceipt (appendReceipt a b) c=appendReceipt a (appendReceipt b c) := by
  simp only [appendReceipt,Charge.add_assoc,List.append_assoc]

theorem appendReceipt_empty_left {pc bankCount n : ℕ}
    (c : Configuration pc bankCount n) (e : Execution pc bankCount n) :
    appendReceipt (emptyReceipt c) e=e := by
  cases e with
  | mk last charge events =>
    cases charge
    simp [appendReceipt,emptyReceipt,Charge.add]

theorem appendReceipt_empty_right {pc bankCount n : ℕ} (e : Execution pc bankCount n) :
    appendReceipt e (emptyReceipt e.last)=e := by
  cases e with
  | mk last charge events =>
    cases charge
    simp [appendReceipt,emptyReceipt,Charge.add]

/-- Elapsed ticks are an observer's receipt, not hidden runtime local data. -/
structure Leaf (pc bankCount n : ℕ) where
  elapsed : ℕ
  receipt : Execution pc bankCount n

def lift {pc bankCount n : ℕ} (first : Execution pc bankCount n)
    (rest : Leaf pc bankCount n) : Leaf pc bankCount n :=
  ⟨rest.elapsed+1,appendReceipt first rest.receipt⟩

/-- Keep every actual branch. Depth zero retains even an unhit leaf, so no
probability or zero-operator branch is silently discarded by a fuel bound. -/
def run {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (hit : Configuration pc bankCount n → Bool) :
    ℕ → Configuration pc bankCount n → List (Leaf pc bankCount n)
  | 0,c => [⟨0,emptyReceipt c⟩]
  | depth+1,c => if hit c then [⟨0,emptyReceipt c⟩] else
      (step P B c).flatMap fun first =>
        (run P B hit depth first.last).map (lift first)

theorem elapsed_le {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (hit : Configuration pc bankCount n → Bool)
    (depth : ℕ) (c : Configuration pc bankCount n) (u : Leaf pc bankCount n)
    (hu : u ∈ run P B hit depth c) : u.elapsed≤depth := by
  induction depth generalizing c u with
  | zero =>
    simp only [run,List.mem_singleton] at hu
    subst u
    exact Nat.zero_le _
  | succ depth ih =>
    by_cases hh : hit c=true
    · simp only [run,if_pos hh,List.mem_singleton] at hu
      subst u
      exact Nat.zero_le _
    · simp only [run,if_neg hh,List.mem_flatMap] at hu
      obtain ⟨first,_,hu⟩ := hu
      simp only [List.mem_map] at hu
      obtain ⟨rest,hrest,rfl⟩ := hu
      exact Nat.succ_le_succ (ih first.last rest hrest)

theorem run_of_hit {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (hit : Configuration pc bankCount n → Bool)
    (depth : ℕ) (c : Configuration pc bankCount n) (hh : hit c=true) :
    run P B hit depth c=[⟨0,emptyReceipt c⟩] := by
  cases depth with
  | zero => rfl
  | succ depth => simp only [run,if_pos hh]

/-- Resume the original machine; there is no artificial dwell at an
intermediate checkpoint. Different leaves use different residual fuels. -/
def resume {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (total : ℕ) (u : Leaf pc bankCount n) :
    List (Execution pc bankCount n) :=
  (HybridController.run P B (total-u.elapsed) u.receipt.last).map
    (appendReceipt u.receipt)

private theorem resume_empty {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (total : ℕ) (c : Configuration pc bankCount n) :
    resume P B total ⟨0,emptyReceipt c⟩=HybridController.run P B total c := by
  change (HybridController.run P B total c).map (appendReceipt (emptyReceipt c))=_
  have hid : appendReceipt (emptyReceipt c)=id := by
    funext e
    exact appendReceipt_empty_left c e
  rw [hid,List.map_id]

private theorem resume_lift {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (total : ℕ)
    (first : Execution pc bankCount n) (rest : Leaf pc bankCount n) :
    resume P B (total+1) (lift first rest)=
      (resume P B total rest).map (appendReceipt first) := by
  simp only [resume,lift,Nat.add_sub_add_right,appendReceipt_last,
    List.map_map,Function.comp_def]
  congr 1
  funext e
  exact appendReceipt_assoc first rest.receipt e

private theorem actual_succ {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (total : ℕ) (c : Configuration pc bankCount n) :
    HybridController.run P B (total+1) c=(step P B c).flatMap fun first =>
      (HybridController.run P B total first.last).map (appendReceipt first) := rfl

/-- Exact ordered-list transport, not just leaf membership or equality of
total mass. It preserves all branch multiplicities, operators and receipts. -/
theorem resume_exact {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (hit : Configuration pc bankCount n → Bool)
    (depth tail : ℕ) (c : Configuration pc bankCount n) :
    HybridController.run P B (depth+tail) c=
      (run P B hit depth c).flatMap (resume P B (depth+tail)) := by
  induction depth generalizing c with
  | zero =>
    simp only [run,List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.zero_add]
    exact (resume_empty P B tail c).symm
  | succ depth ih =>
    by_cases hh : hit c=true
    · rw [run,if_pos hh]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact (resume_empty P B (depth+1+tail) c).symm
    · simp only [Nat.succ_add]
      rw [actual_succ,run,if_neg hh]
      simp only [List.flatMap_assoc,List.flatMap_map]
      congr 1
      funext first
      rw [ih first.last,List.map_flatMap]
      congr 1
      funext rest
      exact (resume_lift P B (depth+tail) first rest).symm

theorem resume_exact_of_le {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (hit : Configuration pc bankCount n → Bool)
    (depth total : ℕ) (c : Configuration pc bankCount n) (h : depth≤total) :
    HybridController.run P B total c=
      (run P B hit depth c).flatMap (resume P B total) := by
  have he : depth+(total-depth)=total := by omega
  simpa only [he] using resume_exact P B hit depth (total-depth) c

/-- This erases padding only after a separately proved real stop at every
leaf. The hit predicate alone, or membership of a few chosen leaves, does not
give the premise. Success versus failure versus fault remains a caller proof
obligation internal to the concrete complete-controller derivation. -/
theorem run_eq_stopped_frontier {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (hit : Configuration pc bankCount n → Bool)
    (depth total : ℕ) (c : Configuration pc bankCount n) (h : depth≤total)
    (hstop : ∀ u ∈ run P B hit depth c,u.receipt.last.stop≠.running) :
    HybridController.run P B total c=
      (run P B hit depth c).map (fun u => u.receipt) := by
  rw [resume_exact_of_le P B hit depth total c h]
  calc
    (run P B hit depth c).flatMap (resume P B total)=
        (run P B hit depth c).flatMap (fun u => [u.receipt]) := by
      apply List.flatMap_congr
      intro u hu
      unfold resume
      rw [HybridController.run_stopped P B (total-u.elapsed) u.receipt.last (hstop u hu)]
      simp only [List.map_cons,List.map_nil]
      change [appendReceipt u.receipt (emptyReceipt u.receipt.last)]=[u.receipt]
      rw [appendReceipt_empty_right]
    _=(run P B hit depth c).map (fun u => u.receipt) := List.map_eq_flatMap.symm

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Frontier

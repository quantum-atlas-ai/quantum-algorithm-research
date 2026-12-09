import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerFrontier
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Composition of proved actual continuation formulas. The leaves and their
elapsed times are mathematical observations; no handler, frame overwrite or
new interpreter is installed in the running controller. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Frontier

def appendLeaf {pc bankCount n : ℕ} (first rest : Leaf pc bankCount n) :
    Leaf pc bankCount n :=
  ⟨first.elapsed+rest.elapsed,appendReceipt first.receipt rest.receipt⟩

def bindLeaves {pc bankCount n : ℕ} (leaves : List (Leaf pc bankCount n))
    (next : Leaf pc bankCount n → List (Leaf pc bankCount n)) : List (Leaf pc bankCount n) :=
  leaves.flatMap fun first => (next first).map (appendLeaf first)

/-- Sequential real stages use their own elapsed times, with no assumption
that a live intermediate configuration can wait for the other branches. -/
theorem bind_continuations {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (c : Configuration pc bankCount n)
    (leaves : List (Leaf pc bankCount n))
    (next : Leaf pc bankCount n → List (Leaf pc bankCount n)) (T U : ℕ)
    (hElapsed : ∀ u∈leaves,u.elapsed ≤ T)
    (hFirst : ∀ fuel : ℕ,T ≤ fuel → HybridController.run P B fuel c=
      leaves.flatMap (resume P B fuel))
    (hNext : ∀ u∈leaves,∀ fuel : ℕ,U ≤ fuel →
      HybridController.run P B fuel u.receipt.last=(next u).flatMap (resume P B fuel)) :
    ∀ fuel : ℕ,T+U ≤ fuel → HybridController.run P B fuel c=
      (bindLeaves leaves next).flatMap (resume P B fuel) := by
  intro fuel hFuel
  rw [hFirst fuel (by omega),bindLeaves,List.flatMap_assoc]
  apply List.flatMap_congr
  intro u hu
  have hRemain : U ≤ fuel-u.elapsed := by have he := hElapsed u hu;omega
  change (HybridController.run P B (fuel-u.elapsed) u.receipt.last).map
    (appendReceipt u.receipt)=_
  rw [hNext u hu (fuel-u.elapsed) hRemain]
  simp only [List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro v _
  simp only [resume,appendLeaf,appendReceipt_last,List.map_map,Function.comp_def,
    Nat.sub_sub]
  congr 1
  funext e
  exact (appendReceipt_assoc u.receipt v.receipt e).symm

/-- A single genuinely executed segment also supplies a live continuation. -/
theorem singleton_continuation {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ) (c : Configuration pc bankCount n)
    (receipt : Execution pc bankCount n) (hRun : HybridController.run P B ticks c=[receipt]) :
    ∀ fuel : ℕ,ticks ≤ fuel → HybridController.run P B fuel c=
      (HybridController.run P B (fuel-ticks) receipt.last).map (appendReceipt receipt) := by
  intro fuel hFuel
  conv_lhs => rw [show fuel=ticks+(fuel-ticks) by omega]
  rw [HybridController.run_add,hRun]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

theorem bind_elapsed_le {pc bankCount n : ℕ}
    (leaves : List (Leaf pc bankCount n))
    (next : Leaf pc bankCount n → List (Leaf pc bankCount n)) (T U : ℕ)
    (hFirst : ∀ u∈leaves,u.elapsed ≤ T)
    (hNext : ∀ u∈leaves,∀ v∈next u,v.elapsed ≤ U) :
    ∀ w∈bindLeaves leaves next,w.elapsed ≤ T+U := by
  intro w hw
  simp only [bindLeaves,List.mem_flatMap,List.mem_map] at hw
  obtain ⟨u,hu,v,hv,rfl⟩ := hw
  exact Nat.add_le_add (hFirst u hu) (hNext u hu v hv)

theorem bind_classical_le {pc bankCount n : ℕ}
    (leaves : List (Leaf pc bankCount n))
    (next : Leaf pc bankCount n → List (Leaf pc bankCount n)) (C D : ℕ)
    (hFirst : ∀ u∈leaves,u.receipt.charge.classical ≤ C)
    (hNext : ∀ u∈leaves,∀ v∈next u,v.receipt.charge.classical ≤ D) :
    ∀ w∈bindLeaves leaves next,w.receipt.charge.classical ≤ C+D := by
  intro w hw
  simp only [bindLeaves,List.mem_flatMap,List.mem_map] at hw
  obtain ⟨u,hu,v,hv,rfl⟩ := hw
  exact Nat.add_le_add (hFirst u hu) (hNext u hu v hv)

/-- Padding is eliminated only after actual stopping has been proved for
EVERY leaf. In particular an active trial/pack/readout label cannot satisfy
this hypothesis and cannot be padded by this theorem. -/
theorem completed_continuation {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (c : Configuration pc bankCount n)
    (leaves : List (Leaf pc bankCount n)) (budget : ℕ)
    (hRun : ∀ fuel : ℕ,budget ≤ fuel → HybridController.run P B fuel c=
      leaves.flatMap (resume P B fuel))
    (hStopped : ∀ u∈leaves,u.receipt.last.stop ≠ .running) :
    ∀ fuel : ℕ,budget ≤ fuel → HybridController.run P B fuel c=
      leaves.map (fun u => u.receipt) := by
  intro fuel hFuel
  rw [hRun fuel hFuel]
  calc
    leaves.flatMap (resume P B fuel)=leaves.flatMap (fun u => [u.receipt]) := by
      apply List.flatMap_congr
      intro u hu
      simp only [resume,HybridController.run_stopped P B _ _ (hStopped u hu),
        List.map_cons,List.map_nil]
      change [appendReceipt u.receipt (emptyReceipt u.receipt.last)]=[u.receipt]
      rw [appendReceipt_empty_right]
    _=leaves.map (fun u => u.receipt) := by
      clear hRun hStopped
      induction leaves with
      | nil => rfl
      | cons u us ih =>
          change u.receipt::us.flatMap (fun v => [v.receipt])=u.receipt::us.map (fun v => v.receipt)
          exact congrArg (List.cons u.receipt) ih

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.Frontier

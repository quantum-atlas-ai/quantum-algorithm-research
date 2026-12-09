import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerBoundary
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerNotes
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerResetBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Paid first-trial entry and the actual reset tree. Original setup tapes are
not overwritten by a proof-side initializer: the reset count comes from the
real framed copy of the qubits tape. Checkpoint notes and all empty drains are
present in the same run as the eventual physical reset leaves.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialEntry
open Turing Matrix

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

abbrev Receipt (n : ℕ) :=
  HybridController.Execution (Fintype.card Label) (Fintype.card Bank) n

def copyBudget (m : ℕ) : ℕ := (5*m.bits.length+4)*(12*m.bits.length+9)

def countStore (S : Store) (m : ℕ) : Store := Function.update S .resetCount m.bits

/-- The caller supplies only actual tape contents at this internal interface.
The three-port copy really preserves qubits and clears its temporary stack. -/
theorem reset_count_copy_source (m : ℕ) (v : Local) (S : Store)
    (hq : S .qubits = m.bits) (hc : S .resetCount = [])
    (ht : S .copyTemporary = []) :
    ∃ u : Local,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.copy .resetCount none) v S)
      (sourceConfig (.decrement .resetCount .borrow) u (countStore S m)) (copyBudget m) := by
  have hp : ∀ j,S (copyBanks .resetCount j) = (binaryCopyInput m.bits).tapes j := by
    intro j
    fin_cases j <;> simp [copyBanks,binaryCopyInput,hq,hc,ht]
  obtain ⟨u,he⟩ := setup_copy .resetCount v S m.bits hp
  refine ⟨u,?_⟩
  rw [setup_copy_frame .resetCount S m.bits hp] at he
  simpa only [copyBanks,afterCopy,countStore,copyBudget,Matrix.cons_val] using he

def copyReceipt {n : ℕ} (m ticks : ℕ) (v u : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) : Receipt n :=
  HybridController.classicalReceipt
    (lowerSourceConfig (.decrement .resetCount .borrow) u (countStore S m)) X ticks
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig (.copy .resetCount none) v S))

theorem reset_count_copy_execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (m : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (hq : S .qubits = m.bits) (hc : S .resetCount = [])
    (ht : S .copyTemporary = []) :
    ∃ (u : Local) (ticks : ℕ),ticks ≤ copyBudget m ∧
      HybridController.run lowered B ticks (samplerConfig (.copy .resetCount none) v S X) =
        [copyReceipt m ticks v u S X] ∧
      (copyReceipt m ticks v u S X).charge.classical ≤ copyBudget m := by
  obtain ⟨u,ticks,hr,hclock⟩ := reset_count_copy_source m v S hq hc ht
  refine ⟨u,ticks,(sampler_ticks_le_clock ticks _ _ hr).trans hclock,?_,hclock⟩
  exact sampler_classical_exact B ticks (.copy .resetCount none)
    (.decrement .resetCount .borrow) v u S (countStore S m) X hr

def entryReceipt {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) : Receipt n :=
  ⟨samplerConfig (.copy .resetCount none) (putIO v none) S X,
    {classical := 53},
    [.note .setupDone (controllerSnapshot S)] ++ List.replicate 17 .classical ++
      [.note .trialBegin (controllerSnapshot S)]⟩

/-- Seventeen empty drains remain seventeen actual instructions costing 51.
Together with both actual checkpoint notes, the entry costs 19 ticks and 53. -/
theorem initial_entry_execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (hS : ∀ b ∈ trialCleanup,S b = []) :
    HybridController.run lowered B 19 (samplerConfig .setupDone v S X) =
      [entryReceipt v S X] := by
  have hclean := trial_clean_run v S hS 17 (by decide)
  have hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource 17 (sourceConfig trialEntry v S) =
      some (sourceConfig .trialBegin (putIO v none) S) := by
    simpa [trialPosition,trialCleanup] using hclean.1
  have hc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource 17 (sourceConfig trialEntry v S) = 51 := by
    exact hclean.2
  have he := sampler_classical_exact B 17 trialEntry .trialBegin v (putIO v none) S S X hr
  rw [hc] at he
  have hmiddle : HybridController.run lowered B 18 (samplerConfig trialEntry v S X) =
      [⟨samplerConfig (.copy .resetCount none) (putIO v none) S X,
        {classical := 52},List.replicate 17 .classical ++
          [.note .trialBegin (controllerSnapshot S)]⟩] := by
    rw [show (18 : ℕ) = 17+1 from rfl,HybridController.run_add,he]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change (HybridController.run lowered B 1
      (samplerConfig .trialBegin (putIO v none) S X)).map
        (HybridController.Frontier.appendReceipt
          (HybridController.classicalReceipt
            (lowerSourceConfig .trialBegin (putIO v none) S) X 17 51)) = _
    rw [trial_begin_note]
    rfl
  rw [show (19 : ℕ) = 1+18 from rfl,HybridController.run_add,setup_done_note]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (HybridController.run lowered B 18 (samplerConfig trialEntry v S X)).map
    (HybridController.Frontier.appendReceipt (controllerNoteReceipt trialEntry .setupDone v S X)) = _
  rw [hmiddle]
  rfl

/-- A reusable trialBegin interface. Its one note is read from the actual S,
then the genuine copy runs for its own witnessed number of instructions. -/
theorem trial_begin_reset_execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (m : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (hq : S .qubits = m.bits) (hc : S .resetCount = [])
    (ht : S .copyTemporary = []) :
    ∃ (u : Local) (ticks : ℕ),ticks ≤ copyBudget m ∧
      HybridController.run lowered B (1+ticks) (samplerConfig .trialBegin v S X) =
        [HybridController.Frontier.appendReceipt
          (controllerNoteReceipt (.copy .resetCount none) .trialBegin v S X)
          (copyReceipt m ticks v u S X)] ∧
      (HybridController.Frontier.appendReceipt
        (controllerNoteReceipt (.copy .resetCount none) .trialBegin v S X)
        (copyReceipt m ticks v u S X)).charge.classical ≤ 1+copyBudget m := by
  obtain ⟨u,ticks,hticks,hr,hclock⟩ := reset_count_copy_execution B m v S X hq hc ht
  refine ⟨u,ticks,hticks,?_,?_⟩
  · rw [HybridController.run_add,trial_begin_note]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change (HybridController.run lowered B ticks
      (samplerConfig (.copy .resetCount none) v S X)).map
        (HybridController.Frontier.appendReceipt
          (controllerNoteReceipt (.copy .resetCount none) .trialBegin v S X)) = _
    rw [hr]
    rfl
  · exact Nat.add_le_add_left hclock 1

def setupReceipt {n : ℕ} (m ticks : ℕ) (v u : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) : Receipt n :=
  HybridController.Frontier.appendReceipt (entryReceipt v S X)
    (copyReceipt m ticks (putIO v none) u S X)

theorem setup_frame_qubits (fields : Fin 5 → Bits) (w cap n : ℕ) :
    setupFrame fields w cap n .qubits = (localPhysicalQubits n).bits := by
  change (2*n+3).bits = (localPhysicalQubits n).bits
  congr 1
  unfold localPhysicalQubits
  omega

/-- The setup frame eliminates every copy-input side condition. No decoded
window, reset count, supplied run, or prepared frame is a final caller input. -/
theorem setup_to_reset {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (fields : Fin 5 → Bits) (w cap : ℕ) (v : Local)
    (X : Operator (HybridController.Dimension n)) :
    ∃ (u : Local) (ticks : ℕ),ticks ≤ copyBudget (localPhysicalQubits n) ∧
      HybridController.run lowered B (19+ticks)
        (samplerConfig .setupDone v (setupFrame fields w cap n) X) =
        [setupReceipt (localPhysicalQubits n) ticks v u (setupFrame fields w cap n) X] ∧
      (setupReceipt (localPhysicalQubits n) ticks v u
        (setupFrame fields w cap n) X).charge.classical ≤ 53+copyBudget (localPhysicalQubits n) := by
  let S := setupFrame fields w cap n
  obtain ⟨u,ticks,hticks,hr,hclock⟩ := reset_count_copy_execution B
    (localPhysicalQubits n) (putIO v none) S X
    (setup_frame_qubits fields w cap n) rfl rfl
  refine ⟨u,ticks,hticks,?_,?_⟩
  · rw [HybridController.run_add,initial_entry_execution B v S X
      (setup_frame_trial_empty fields w cap n)]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change (HybridController.run lowered B ticks
      (samplerConfig (.copy .resetCount none) (putIO v none) S X)).map
        (HybridController.Frontier.appendReceipt (entryReceipt v S X)) = _
    rw [hr]
    rfl
  · exact Nat.add_le_add_left hclock 53

theorem count_store_protected (S : Store) (m : ℕ) (b : Bank) (hb : b ≠ .resetCount) :
    countStore S m b = S b := by
  simp only [countStore,Function.update_of_ne hb]

theorem count_store_cleared (S : Store) (m : ℕ)
    (hc : S .resetCount = []) (ha : S (.operand 0) = []) :
    ResetTree.clearedStore (countStore S m) = S := by
  unfold ResetTree.clearedStore countStore
  rw [Function.update_idem]
  have hcount : Function.update S .resetCount [] = S := by
    rw [←hc]
    exact Function.update_eq_self _ _
  rw [hcount,←ha]
  exact Function.update_eq_self _ _

theorem setup_receipt_public {n : ℕ} (m ticks : ℕ) (v u : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) :
    (setupReceipt m ticks v u S X).charge.public = HybridController.zeroPublic := rfl

theorem setup_receipt_outcomes {n : ℕ} (m ticks : ℕ) (v u : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) :
    ResetTree.outcomes (setupReceipt m ticks v u S X).events = [] := by
  change ResetTree.outcomes
    (([.note .setupDone (controllerSnapshot S)] ++ List.replicate 17 .classical ++
      [.note .trialBegin (controllerSnapshot S)]) ++ List.replicate ticks .classical) = []
  rw [ResetTree.outcomes_append,ResetTree.outcomes_append,ResetTree.outcomes_append,
    ResetTree.outcomes_classical,ResetTree.outcomes_classical]
  rfl

def resetEntryBudget (n : ℕ) : ℕ :=
  53+copyBudget (localPhysicalQubits n)+
    ResetTree.budget (localPhysicalQubits n) (localPhysicalQubits n).bits.length
      (localPhysicalQubits n)

/-- The complete first reset returns every protected setup tape exactly. The
equivalence e and its same observed leaf also govern the correction-gate bill.
All branch operators, including zero, remain represented. -/
structure SetupGood (n : ℕ) (e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n)
    (fields : Fin 5 → Bits) (w cap : ℕ) (u : Local)
    (X : Operator (HybridController.Dimension n))
    (b : Reg (localPhysicalQubits n)) (path : ResetTree.Leaf n) : Prop where
  last_eq : path.receipt.last =
    samplerConfig .maskInitialize (ResetTree.finalLocal u) (setupFrame fields w cap n)
      ((wireResetInstrument (localPhysicalQubits n)).branch (e b) X)
  public_eq : path.receipt.charge.public =
    ⟨0,0,0,(observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).gates,
      (observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).measurements⟩
  outcomes_eq : ResetTree.outcomes path.receipt.events = List.ofFn b
  observed_outcomes : (ResetTree.outcomes path.receipt.events).map
      (fun bit => (2,if bit then 1 else 0)) =
    (observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).outcomes
  elapsed_le : path.elapsed ≤ resetEntryBudget n
  classical_le : path.receipt.charge.classical ≤ resetEntryBudget n

/-- Complete original-setup-frame consumer. The original setup producer is
the source of this frame; this theorem then executes both notes, every drain,
the qubits copy, and the full actual reset. Distinct reset leaves use their
own residual fuel and retain the same CP/ledger leaf chosen before all X.
-/
theorem setup_reset_execution (n : ℕ) :
    ∃ e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n,
    ∀ (B : Matrix (Reg n) (Reg n) ℂ) (fields : Fin 5 → Bits) (w cap : ℕ)
      (v : Local) (X : Operator (HybridController.Dimension n)),
    ∃ (u : Local) (ticks : ℕ) (resetPaths : Bits → ResetTree.Leaf n),
      ticks ≤ copyBudget (localPhysicalQubits n) ∧
      let paid := setupReceipt (localPhysicalQubits n) ticks v u (setupFrame fields w cap n) X
      let paths := fun bits => HybridController.FrontierCalls.prepend (19+ticks) paid (resetPaths bits)
      (∀ b : Reg (localPhysicalQubits n),SetupGood n e fields w cap u X b (paths (List.ofFn b))) ∧
      ∀ fuel : ℕ,resetEntryBudget n ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .setupDone v (setupFrame fields w cap n) X) =
        (SamplerTree.histories (localPhysicalQubits n)).flatMap (fun bits =>
          (HybridController.run lowered B (fuel-(paths bits).elapsed) (paths bits).receipt.last).map
            (HybridController.Frontier.appendReceipt (paths bits).receipt)) := by
  obtain ⟨e,hreset⟩ := ResetBridge.execution n
  refine ⟨e,?_⟩
  intro B fields w cap v X
  let S := setupFrame fields w cap n
  let m := localPhysicalQubits n
  obtain ⟨u,ticks,hticks,hprefix,hprice⟩ := setup_to_reset B fields w cap v X
  change ticks ≤ copyBudget m at hticks
  have hcount : S .resetCount = [] := rfl
  have haddress : S (.operand 0) = [] := rfl
  have htemporary : S .counterTemporary = [] := rfl
  have hinput : countStore S m .resetCount = m.bits := by simp [countStore]
  have hstartAddress : countStore S m (.operand 0) = [] := by
    simpa only [countStore,Function.update_of_ne (by decide :
      Bank.operand 0 ≠ Bank.resetCount)] using haddress
  have hstartTemporary : countStore S m .counterTemporary = [] := by
    simpa only [countStore,Function.update_of_ne (by decide :
      Bank.counterTemporary ≠ Bank.resetCount)] using htemporary
  obtain ⟨resetPaths,hgood,hcontinue⟩ := hreset B u (countStore S m) m.bits X
    hinput hstartAddress hstartTemporary (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits m)
  let paid := setupReceipt m ticks v u S X
  have hpaidprice : paid.charge.classical ≤ 53+copyBudget m := hprice
  refine ⟨u,ticks,resetPaths,hticks,?_,?_⟩
  · intro b
    have hg := hgood b
    constructor
    · change (resetPaths (List.ofFn b)).receipt.last = _
      rw [hg.last_eq]
      change samplerConfig .maskInitialize (ResetTree.finalLocal u)
        (ResetTree.clearedStore (countStore S m))
        ((wireResetInstrument m).branch (e b) X) = _
      rw [count_store_cleared S m hcount haddress]
    · change (setupReceipt m ticks v u S X).charge.public.add
        (resetPaths (List.ofFn b)).receipt.charge.public = _
      rw [setup_receipt_public,hg.public_eq]
      simp only [HybridController.zeroPublic,HybridController.PublicCharge.add,Nat.zero_add]
    · change ResetTree.outcomes
        ((setupReceipt m ticks v u S X).events++(resetPaths (List.ofFn b)).receipt.events) = _
      rw [ResetTree.outcomes_append,setup_receipt_outcomes,hg.outcomes_eq,List.nil_append]
    · change (ResetTree.outcomes
        ((setupReceipt m ticks v u S X).events++(resetPaths (List.ofFn b)).receipt.events)).map _ = _
      rw [ResetTree.outcomes_append,setup_receipt_outcomes,List.nil_append]
      exact hg.observed_outcomes
    · change (19+ticks)+(resetPaths (List.ofFn b)).elapsed ≤ resetEntryBudget n
      have hr := hg.elapsed_le
      change (19+ticks)+(resetPaths (List.ofFn b)).elapsed ≤
        53+copyBudget m+ResetTree.budget m m.bits.length m
      change (resetPaths (List.ofFn b)).elapsed ≤ ResetTree.budget m m.bits.length m at hr
      omega
    · change paid.charge.classical+(resetPaths (List.ofFn b)).receipt.charge.classical ≤ resetEntryBudget n
      have hr := hg.classical_le
      change paid.charge.classical+(resetPaths (List.ofFn b)).receipt.charge.classical ≤
        53+copyBudget m+ResetTree.budget m m.bits.length m
      exact Nat.add_le_add hpaidprice hr
  · intro fuel hfuel
    change 53+copyBudget m+ResetTree.budget m m.bits.length m ≤ fuel at hfuel
    have htime : 19+ticks ≤ fuel := by
      omega
    have hroom : ResetTree.budget m m.bits.length m ≤ fuel-(19+ticks) := by
      omega
    have hp : HybridController.run lowered B (19+ticks) (samplerConfig .setupDone v S X) = [paid] :=
      hprefix
    conv_lhs => rw [show fuel = (19+ticks)+(fuel-(19+ticks)) by omega]
    rw [HybridController.run_add,hp]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change (HybridController.run lowered B (fuel-(19+ticks))
      (samplerConfig (.decrement .resetCount .borrow) u (countStore S m) X)).map
        (HybridController.Frontier.appendReceipt paid) = _
    rw [hcontinue (fuel-(19+ticks)) hroom]
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro bits _
    change (HybridController.run lowered B ((fuel-(19+ticks))-(resetPaths bits).elapsed)
      (resetPaths bits).receipt.last).map
        (fun rest => HybridController.Frontier.appendReceipt paid
          (HybridController.Frontier.appendReceipt (resetPaths bits).receipt rest)) =
      (HybridController.run lowered B (fuel-((19+ticks)+(resetPaths bits).elapsed))
        (resetPaths bits).receipt.last).map
          (HybridController.Frontier.appendReceipt
            (HybridController.Frontier.appendReceipt paid (resetPaths bits).receipt))
    rw [Nat.sub_sub]
    congr 1
    funext rest
    exact (HybridController.Frontier.appendReceipt_assoc paid (resetPaths bits).receipt rest).symm

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.TrialEntry

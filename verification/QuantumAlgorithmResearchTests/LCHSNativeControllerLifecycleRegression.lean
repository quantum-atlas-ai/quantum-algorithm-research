import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerResetBridge
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerMaskBridge
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerReadout
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSpace
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTerminal
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerRetry
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerNotes
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
import Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Papers.SpinFreeSim13.RegisterCount
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Independent actual lifecycle component consumers. These statements retain
all operators and branch records. They do not assert the full G110 original-input
controller, retry composition or H^16 cost theorem. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace Qatlib.Tests.NativeControllerLifecycle
open Matrix Turing
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

/-- One reset-instrument indexing is chosen before all oracles, frames and
operators. The actual tree retains its complete observed ledger. -/
def ResetExpected : Prop :=
  ∀ n : ℕ,∃ e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n,
    ∀ (B : Matrix (Reg n) (Reg n) ℂ) (v : Local) (S : Store) (input : QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.Bits)
      (X : Operator (HybridController.Dimension n)),
    S .resetCount=input → S (.operand 0)=[] → S .counterTemporary=[] →
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=localPhysicalQubits n →
    ∃ paths : QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.Bits → ResetTree.Leaf n,
      (∀ b : Reg (localPhysicalQubits n),
        (paths (List.ofFn b)).receipt.last=
          samplerConfig .maskInitialize (ResetTree.finalLocal v)
            (Function.update (Function.update S .resetCount []) (.operand 0) [])
            ((wireResetInstrument (localPhysicalQubits n)).branch (e b) X) ∧
        (paths (List.ofFn b)).receipt.charge.public=
          ⟨0,0,0,(observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).gates,
            (observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).measurements⟩ ∧
        ResetTree.outcomes (paths (List.ofFn b)).receipt.events=List.ofFn b ∧
        (ResetTree.outcomes (paths (List.ofFn b)).receipt.events).map
          (fun bit => (2,if bit then 1 else 0))=
          (observedLeaf 1 (wireResetProgram (localPhysicalQubits n)) (e b)).outcomes ∧
        (paths (List.ofFn b)).elapsed ≤
          ResetTree.budget (localPhysicalQubits n) input.length (localPhysicalQubits n) ∧
        (paths (List.ofFn b)).receipt.charge.classical ≤
          ResetTree.budget (localPhysicalQubits n) input.length (localPhysicalQubits n)) ∧
      ∀ fuel : ℕ,ResetTree.budget (localPhysicalQubits n) input.length (localPhysicalQubits n) ≤ fuel →
      HybridController.run lowered B fuel
          (samplerConfig (.decrement .resetCount .borrow) v S X)=
        (SamplerTree.histories (localPhysicalQubits n)).flatMap (fun bits =>
          (HybridController.run lowered B (fuel-(paths bits).elapsed)
            (paths bits).receipt.last).map
              (HybridController.Frontier.appendReceipt (paths bits).receipt))

theorem reset_expected : ResetExpected := by
  intro n
  obtain ⟨e,he⟩ := ResetBridge.execution n
  refine ⟨e,?_⟩
  intro B v S input X hb ha ht hk
  obtain ⟨paths,hgood,hRun⟩ := he B v S input X hb ha ht hk
  refine ⟨paths,?_,hRun⟩
  intro b
  have hg := hgood b
  exact ⟨hg.last_eq,hg.public_eq,hg.outcomes_eq,hg.observed_outcomes,
    hg.elapsed_le,hg.classical_le⟩

def ReadoutExpected : Prop :=
  ∀ (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ) (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)),S (.operand 0)=[] →
    HybridController.run lowered B 4 (samplerConfig .label0 v S X)=
      [false,true].flatMap (fun bzero => [false,true].map (fun bone =>
        (⟨samplerConfig .readoutDone
            (putSecond (putIO (putFirst (putIO v (some bzero)) bzero) (some bone)) bone)
            (Function.update S (.operand 0) [true])
            (conjBranch (FineLabel.labelProjector n (bzero,bone)) X),
          {classical := 7,measurements := 2},
          [.measure [] bzero,.classical,.measure [true] bone,.classical]⟩ :
          HybridController.Execution (Fintype.card Label) (Fintype.card Bank) n)))

theorem readout_expected : ReadoutExpected := by
  intro n B v S X ha
  simpa only [Readout.receipt,Readout.finalLocal,Readout.firstLocal,
    Readout.finalStore,FineLabel.branch_eq] using Readout.execution B v S X ha

/-- The source-mask operation starts from the original basis tape and its
actual paid initialization entry. No completed matrix or run is an input. -/
def MaskExpected : Prop :=
  ∀ (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ) (v : Local) (S : Store)
    (i₀ : Reg n) (X : Operator (HybridController.Dimension n)),
    S (.operand 0)=[] → S (.original 4)=(List.ofFn i₀).reverse →
    S .copyRestore=[] → S .maskScan=[] → S .counterTemporary=[] →
    ∃ (ticks : ℕ) (receipt : HybridController.Execution
      (Fintype.card Label) (Fintype.card Bank) n),
      receipt.last=samplerConfig (.copy .coinCount none) (putIO v none)
        (Function.update (Function.update S .maskScan []) (.operand 0) (2+n).bits)
        (conjBranch (NativeInitialized.sourceMask n i₀) X) ∧
      receipt.charge.public=⟨0,0,0,(List.ofFn i₀).count true,0⟩ ∧
      HybridController.requestRecords receipt.events=NativeWord.sourceFlips i₀ ∧
      ticks ≤ 4096*(n+1)^3 ∧ receipt.charge.classical ≤ 4096*(n+1)^3 ∧
      HybridController.run lowered B ticks (samplerConfig .maskInitialize v S X)=[receipt] ∧
      ∀ fuel : ℕ,4096*(n+1)^3 ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .maskInitialize v S X)=
        (HybridController.run lowered B (fuel-ticks) receipt.last).map
          (HybridController.Frontier.appendReceipt receipt)

theorem mask_expected : MaskExpected := by
  intro n B v S i₀ X ha ho hc hm ht
  simpa only [Mask.finalStore,NativeWord.basisBits,Mask.ones_eq_count] using
    Mask.basis_complete n B v S i₀ X ha ho hc hm ht

/-- Every terminal bank is actually drained before the paid halt. The quantum
operator is preserved for acceptance and terminal failure alike. -/
def TerminalExpected : Prop :=
  ∀ (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ) (accepted : Bool)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)),
    ∃ (ticks : ℕ) (u : Local) (price : ℕ),
      ticks ≤ price ∧ price ≤ terminalPrefixCost S finalCleanup.length ∧
      HybridController.run lowered B (ticks+1)
        (samplerConfig (terminalEntry accepted) v S X)=
        [⟨{samplerConfig (if accepted then .accept else .reject) u (fun _ => []) X with
            stop := if accepted then .success else .failure},
          {classical := price+1},List.replicate ticks .classical++[.halt accepted]⟩]

theorem terminal_expected : TerminalExpected := by
  intro n B accepted v S X
  exact terminal_execution_with_clock B accepted v S X

/-- Storage includes the saved input tapes; all prefixes and all real leaves
are quantified, even when a branch operator has zero trace. -/
def SpaceExpected : Prop :=
  ∀ (pc bankCount n : ℕ) (P : HybridController.Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks bound : ℕ)
    (c : HybridController.Configuration pc bankCount n),
    (∀ e ∈ HybridController.run P B ticks c,e.charge.classical ≤ bound) →
    ∀ j ≤ ticks,∀ e ∈ HybridController.run P B j c,
      HybridController.storedBits e.last.classical ≤
        HybridController.storedBits c.classical+bound

theorem space_expected : SpaceExpected := by
  intro pc bankCount n P B ticks bound c hbound
  exact HybridController.Space.all_prefix_storage_le P B ticks bound c hbound

/-- This executes the actual two measurements on a zero operator. All four
ordered leaves, the two measurement events and their paid classical writes
remain in the run. -/
theorem zero_operator_four_leaves (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (ha : S (.operand 0)=[]) :
    let leaves := HybridController.run lowered B 4
      (samplerConfig .label0 v S (0 : Operator (HybridController.Dimension n)))
    leaves.length=4 ∧ leaves.map (fun e => e.last.quantum)=[0,0,0,0] ∧
      leaves.map (fun e => e.charge.classical)=[7,7,7,7] ∧
      leaves.map (fun e => e.charge.public)=
        [⟨0,0,0,0,2⟩,⟨0,0,0,0,2⟩,⟨0,0,0,0,2⟩,⟨0,0,0,0,2⟩] ∧
      leaves.map (fun e => HybridController.measurementEvents e.events)=
        [[([],false),([true],false)],[([],false),([true],true)],
         [([],true),([true],false)],[([],true),([true],true)]] := by
  dsimp only
  rw [readout_expected n B v S 0 ha]
  simp [HybridController.Charge.public,HybridController.measurementEvents,samplerConfig]

/-- A final failed attempt consumes its remaining counter and reaches actual
terminal cleanup; this segment contains no further measurement or reset. -/
theorem last_failure_source (v : Local) (S : Store) (input : QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.Bits)
    (hs : S .remaining=input) (ht : S .counterTemporary=[])
    (htrim : S .trim=[]) (hcount : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=1) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.decrement .remaining .borrow) v S)
      (sourceConfig (terminalEntry false) (putIO (putCounter v (true,none)) none)
        (Function.update S .remaining [])) (110*(1+input.length)^2+3) :=
  remaining_last_failure v S input hs ht htrim hcount

#print axioms reset_expected
#print axioms readout_expected
#print axioms mask_expected
#print axioms terminal_expected
#print axioms space_expected
#print axioms zero_operator_four_leaves
#print axioms last_failure_source
end Qatlib.Tests.NativeControllerLifecycle

import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerResetLoop
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSamplingExecution
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Actual checkpoint instructions and the label-result test. The event carries
the snapshot read by the fixed program from its real current tapes. These
single-step bridges neither assume the end-to-end dataflow nor fill a snapshot
from an expected word. The readout decision is a paid classical branch.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing

open scoped Classical

/-- Generic actual note semantics, before any concrete controller dataflow. -/
theorem note_primitive {pc bankCount n : ℕ} (P : HybridController.Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (q next : Fin pc) (mark : HybridController.Mark)
    (v : HybridController.Local) (S : Fin bankCount → Bits)
    (X : Operator (HybridController.Dimension n)) (hc : P.code q = .note mark next) :
    HybridController.step P B ⟨⟨some q,v,S⟩,X,.running⟩ =
      [⟨⟨⟨some next,v,S⟩,X,.running⟩,{classical := 1},
        [.note mark (HybridController.snapshot P ⟨some q,v,S⟩)]⟩] := by
  simp [HybridController.step,hc,HybridController.single,HybridController.advance]

/-- This register interpretation is proved against snapshot on the actual
lowered configuration. It does not compute or validate a word or schedule. -/
def controllerSnapshot (S : Store) : HybridController.Snapshot :=
  ⟨S .window,S .cap,S .rounds,S .rawSnapshot,S .chronologicalSnapshot⟩

theorem controller_snapshot (l : Label) (v : Local) (S : Store) :
    HybridController.snapshot lowered (lowerSourceConfig l v S) = controllerSnapshot S := by
  simp only [HybridController.snapshot,lowerSourceConfig,NativeControllerAssembly.mapConfig,
    sourceConfig,NativeControllerAssembly.reindexStore,lowered,program,
    NativeControllerAssembly.Program.lower,Equiv.symm_apply_apply,controllerSnapshot]

def controllerNoteReceipt {n : ℕ} (next : Label) (mark : HybridController.Mark)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.Execution (Fintype.card Label) (Fintype.card Bank) n :=
  ⟨samplerConfig next v S X,{classical := 1},[.note mark (controllerSnapshot S)]⟩

theorem controller_note_step {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (l next : Label) (mark : HybridController.Mark) (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (hc : code l = .note mark next) :
    HybridController.step lowered B (samplerConfig l v S X) =
      [controllerNoteReceipt next mark v S X] := by
  have hc' : lowered.code (Fintype.equivFin Label l) =
      .note mark (Fintype.equivFin Label next) := by
    simp only [lowered,program,NativeControllerAssembly.Program.lower,
      Equiv.symm_apply_apply,hc,NativeControllerAssembly.mapInstruction,
      NativeControllerAssembly.lowerInstruction]
  change HybridController.step lowered B ⟨lowerSourceConfig l v S,X,.running⟩ = _
  have he := note_primitive lowered B (Fintype.equivFin Label l)
    (Fintype.equivFin Label next) mark v
    (NativeControllerAssembly.reindexStore (Fintype.equivFin Bank) S) X hc'
  change HybridController.step lowered B ⟨lowerSourceConfig l v S,X,.running⟩ =
    [⟨samplerConfig next v S X,{classical := 1},
      [.note mark (HybridController.snapshot lowered (lowerSourceConfig l v S))]⟩] at he
  rw [controller_snapshot l v S] at he
  exact he

theorem controller_note_run {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (l next : Label) (mark : HybridController.Mark) (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (hc : code l = .note mark next) :
    HybridController.run lowered B 1 (samplerConfig l v S X) =
      [controllerNoteReceipt next mark v S X] := by
  rw [controller_run_one,controller_note_step B l next mark v S X hc]

theorem setup_done_note {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.run lowered B 1 (samplerConfig .setupDone v S X) =
      [controllerNoteReceipt trialEntry .setupDone v S X] :=
  controller_note_run B .setupDone trialEntry .setupDone v S X rfl

theorem trial_begin_note {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.run lowered B 1 (samplerConfig .trialBegin v S X) =
      [controllerNoteReceipt (.copy .resetCount none) .trialBegin v S X] :=
  controller_note_run B .trialBegin (.copy .resetCount none) .trialBegin v S X rfl

theorem word_ready_note {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.run lowered B 1 (samplerConfig .wordReady v S X) =
      [controllerNoteReceipt (.dispatch (.boot .emit)) .wordReady v S X] :=
  controller_note_run B .wordReady (.dispatch (.boot .emit)) .wordReady v S X rfl

theorem readout_done_note {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.run lowered B 1 (samplerConfig .readoutDone v S X) =
      [controllerNoteReceipt .testLabels .readoutDone v S X] :=
  controller_note_run B .readoutDone .testLabels .readoutDone v S X rfl

theorem controller_note_fields {n : ℕ} (next : Label) (mark : HybridController.Mark)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    (controllerNoteReceipt next mark v S X).last = samplerConfig next v S X ∧
    (controllerNoteReceipt next mark v S X).charge.classical = 1 ∧
    (controllerNoteReceipt next mark v S X).charge.public = HybridController.zeroPublic ∧
    (controllerNoteReceipt next mark v S X).events = [.note mark (controllerSnapshot S)] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def afterLabelTest (v : Local) : Label :=
  if FineLabel.accept (v.native.builder.first,v.native.builder.second) then
    terminalEntry true else .decrement .remaining .borrow

/-- There is a real source transition, even though its TM2 branch body has
zero scan cost. stackRunClock charges the enclosing transition one unit. -/
theorem test_labels_source (v : Local) (S : Store) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource 1 (sourceConfig .testLabels v S) =
      some (sourceConfig (afterLabelTest v) v S) := by
  cases htest : (!v.native.builder.first) && (!v.native.builder.second) <;>
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
      afterLabelTest,FineLabel.accept,htest]

theorem test_labels_clock (v : Local) (S : Store) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource 1 (sourceConfig .testLabels v S) = 1 := by
  simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]

theorem test_labels_execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.run lowered B 1 (samplerConfig .testLabels v S X) =
      [HybridController.classicalReceipt (lowerSourceConfig (afterLabelTest v) v S) X 1 1] := by
  simpa only [test_labels_clock v S] using sampler_classical_exact B 1 .testLabels
    (afterLabelTest v) v v S S X (test_labels_source v S)

theorem after_label_test_result (v : Local) (z : FineLabel.Outcome)
    (hfirst : v.native.builder.first = z.1) (hsecond : v.native.builder.second = z.2) :
    afterLabelTest v =
      if FineLabel.accept z then terminalEntry true else .decrement .remaining .borrow := by
  unfold afterLabelTest
  rw [hfirst,hsecond]

/-- The two stored bits are read by the actual branch. No quantum operator is
replaced at failure; the remaining counter code or terminal cleanup is next. -/
theorem test_labels_result {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (z : FineLabel.Outcome) (hfirst : v.native.builder.first = z.1)
    (hsecond : v.native.builder.second = z.2) :
    HybridController.run lowered B 1 (samplerConfig .testLabels v S X) =
      [HybridController.classicalReceipt
        (lowerSourceConfig
          (if FineLabel.accept z then terminalEntry true else .decrement .remaining .borrow)
          v S) X 1 1] := by
  rw [test_labels_execution,after_label_test_result v z hfirst hsecond]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController

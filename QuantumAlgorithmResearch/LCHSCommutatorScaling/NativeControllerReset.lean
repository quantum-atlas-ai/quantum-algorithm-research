import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSamplerLoop
import QuantumAlgorithmResearch.DenseHistory.WireReset
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual measurement/conditional-X/reset-counter segments of the fixed native
controller. A reset is built from the two real measurement leaves and a paid X,
not from a free replacement channel. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing Matrix

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

/-- The port interpretation is unchanged by finite-bank lowering. -/
theorem controller_arguments (l : Label) (v : Local) (S : Store) :
    HybridController.arguments lowered (lowerSourceConfig l v S) =
      fun i => S (.operand i) := by
  funext i
  simp only [HybridController.arguments,lowerSourceConfig,
    NativeControllerAssembly.mapConfig,sourceConfig,
    NativeControllerAssembly.reindexStore,lowered,program,
    NativeControllerAssembly.Program.lower,Equiv.symm_apply_apply]

theorem controller_known_step {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (l next : Label) (gate : HybridController.GateTag)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (hc : code l = .known gate next) :
    HybridController.step lowered B (samplerConfig l v S X) =
      [⟨samplerConfig next v S
          (conjBranch (HybridController.knownMatrix n gate (fun i => S (.operand i))) X),
        {classical := 1,gates := 1},[.known gate (fun i => S (.operand i))]⟩] := by
  have hc' : lowered.code (Fintype.equivFin Label l) =
      .known gate (Fintype.equivFin Label next) := by
    simp only [lowered,program,NativeControllerAssembly.Program.lower,
      Equiv.symm_apply_apply,hc,NativeControllerAssembly.mapInstruction,
      NativeControllerAssembly.lowerInstruction]
  change HybridController.step lowered B ⟨lowerSourceConfig l v S,X,.running⟩ = _
  simp only [HybridController.step,lowerSourceConfig,NativeControllerAssembly.mapConfig,
    sourceConfig,Option.map_some,ne_eq,not_true_eq_false,if_false,hc',
    HybridController.single,HybridController.advance]
  change [(⟨samplerConfig next v S
      (conjBranch (HybridController.knownMatrix n gate
        (HybridController.arguments lowered (lowerSourceConfig l v S))) X),
      {classical := 1,gates := 1},
      [.known gate (HybridController.arguments lowered (lowerSourceConfig l v S))]⟩ :
      HybridController.Execution (Fintype.card Label) (Fintype.card Bank) n)] = _
  rw [controller_arguments]

def controllerMeasureReceipt {n : ℕ} (zero one : Label) (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bit : Bool) :
    HybridController.Execution (Fintype.card Label) (Fintype.card Bank) n :=
  ⟨samplerConfig (if bit then one else zero) (putIO v (some bit)) S
      (conjBranch (HybridController.measuredProjector n (S (.operand 0)) bit) X),
    {classical := 1,measurements := 1},[.measure (S (.operand 0)) bit]⟩

/-- Both actual measurement branches are retained for every operator X. -/
theorem controller_measure_step {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (l zero one : Label) (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (hc : code l = .measure zero one) :
    HybridController.step lowered B (samplerConfig l v S X) =
      [false,true].map (controllerMeasureReceipt zero one v S X) := by
  have hc' : lowered.code (Fintype.equivFin Label l) =
      .measure (Fintype.equivFin Label zero) (Fintype.equivFin Label one) := by
    simp only [lowered,program,NativeControllerAssembly.Program.lower,
      Equiv.symm_apply_apply,hc,NativeControllerAssembly.mapInstruction,
      NativeControllerAssembly.lowerInstruction]
  have hp : lowered.operands 0 = Fintype.equivFin Bank (.operand 0) := rfl
  simp [HybridController.step,samplerConfig,NativeControllerAssembly.mapConfig,
    sourceConfig,hc',hp,controllerMeasureReceipt,HybridController.single,
    HybridController.advance,NativeControllerAssembly.reindexStore,
    HybridController.putIO,putIO]

theorem reset_measure_step {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.step lowered B (samplerConfig .resetMeasure v S X) =
      [false,true].map (controllerMeasureReceipt (.increment .resetAddress .carry) .resetX v S X) :=
  controller_measure_step B .resetMeasure (.increment .resetAddress .carry) .resetX v S X rfl

theorem reset_x_step {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.step lowered B (samplerConfig .resetX v S X) =
      [⟨samplerConfig (.increment .resetAddress .carry) v S
          (conjBranch (HybridController.knownMatrix n .x (fun i => S (.operand i))) X),
        {classical := 1,gates := 1},[.known .x (fun i => S (.operand i))]⟩] :=
  controller_known_step B .resetX (.increment .resetAddress .carry) .x v S X rfl

theorem reset_projector (n j : ℕ) (hj : j < localPhysicalQubits n) (bit : Bool) :
    HybridController.measuredProjector n j.bits bit =
      Projector (Finset.univ.filter fun x =>
        wireResetLabel (localPhysicalQubits n) ⟨j,hj⟩ x = boolEquivFin2 bit) := by
  simp [HybridController.measuredProjector,HybridController.wireReadout,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits,hj]

theorem reset_known_x (n j : ℕ) (hj : j < localPhysicalQubits n)
    (args : Fin 5 → Bits) (ha : args 0 = j.bits) :
    HybridController.knownMatrix n .x args = wireResetX (localPhysicalQubits n) ⟨j,hj⟩ := by
  have hj' : j < 2*n+3 := by unfold localPhysicalQubits at hj; omega
  simp only [HybridController.knownMatrix,HybridController.descriptorOpcode,
    HybridController.argumentValues,ha,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits]
  change relabelGate (localPhysicalFinCode n)
    (instructionMatrix (1 : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ)
      (if h : j < 2*n+3 then .gate (reflectionGateMatrix
        (.inl (NativeWord.physicalWire n j h,PauliX))) else .gate 1)) = _
  rw [dif_pos hj']
  change relabelGate (bitVecEquiv (localPhysicalQubits n))
    (wireGate (localPhysicalQubits n) (NativeWord.physicalWire n j hj') PauliX) = _
  have hwire : NativeWord.physicalWire n j hj' = (⟨j,hj⟩ : Fin (localPhysicalQubits n)) := Fin.ext rfl
  rw [hwire]
  ext x y
  simp only [wireGate,wireResetX,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_symm,Equiv.apply_symm_apply]

theorem reset_test_step (v : Local) (S : Store) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .resetTest v S)
      (sourceConfig (if v.native.builder.counter.1 then .resetMeasure else .drain .resetCount 0) v S) 1 := by
  refine ⟨1,?_,?_⟩
  · cases h : v.native.builder.counter.1 <;>
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,h]
  · cases h : v.native.builder.counter.1 <;>
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,h]

theorem reset_next_measure (v : Local) (S : Store) (input : Bits)
    (hb : S .resetCount = input) (ht : S .counterTemporary = [])
    (hp : 0 < Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input) :
    ∃ output : Bits,output.length = input.length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue output+1 = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.decrement .resetCount .borrow) v S)
        (sourceConfig .resetMeasure (putCounter v (true,none))
          (Function.update S .resetCount output)) (10*(1+input.length)^2+1) := by
  obtain ⟨output,hlen,hvalue,he⟩ := sampling_counter_positive .resetCount v S input hb ht hp
  have htest := reset_test_step (putCounter v (true,none)) (Function.update S .resetCount output)
  exact ⟨output,hlen,hvalue,he.trans htest⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController

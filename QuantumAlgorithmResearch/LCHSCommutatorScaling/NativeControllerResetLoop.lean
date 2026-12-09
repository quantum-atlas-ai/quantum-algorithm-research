import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerReset
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Papers.SingleQuery97.MainResults.ResourceProgram
open Qatlib.Papers.SingleQuery97.MainResults.ResourceProgram
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Paid reset-control segments and exact variable-duration continuations.
An intermediate live address/initialization label is never padded as a halt. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing Matrix

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

theorem controller_run_one {pc bankCount n : ℕ} (P : HybridController.Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (c : HybridController.Configuration pc bankCount n) :
    HybridController.run P B 1 c = HybridController.step P B c := by
  change (HybridController.step P B c).flatMap (fun first =>
    [HybridController.Frontier.appendReceipt first
      (HybridController.Frontier.emptyReceipt first.last)]) = _
  simp only [HybridController.Frontier.appendReceipt_empty_right,List.flatMap_singleton']

theorem reset_address_increment (v : Local) (S : Store) (j : ℕ)
    (hj : S (.operand 0) = j.bits) (ht : S .counterTemporary = []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.increment .resetAddress .carry) v S)
      (sourceConfig (.decrement .resetCount .borrow) (putIO v none)
        (Function.update S (.operand 0) (j+1).bits)) (50*(1+j.bits.length)^2) := by
  have h := setup_increment_exact .resetAddress v S j.bits hj ht
  simpa only [afterIncrement,incrementBank,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.word_bits] using h

/-- The unsuccessful counter scan and BOTH drains are real source operations.
The counter's all-ones underflow word is paid for before the address is cleared. -/
theorem reset_finish (v : Local) (S : Store) (input address : Bits)
    (hb : S .resetCount = input) (ht : S .counterTemporary = [])
    (ha : S (.operand 0) = address) (hz : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input = 0) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.decrement .resetCount .borrow) v S)
      (sourceConfig .maskInitialize (putIO (putCounter v (false,none)) none)
        (Function.update (Function.update S .resetCount []) (.operand 0) []))
      (20*(1+input.length+address.length)^2) := by
  have h₁ := sampling_counter_zero .resetCount v S input hb ht hz
  let T := Function.update S .resetCount (List.replicate input.length true)
  have h₂ := reset_test_step (putCounter v (false,none)) T
  have h₃ := setup_drain .resetCount (putCounter v (false,none)) T
    (List.replicate input.length true) (by simp [T,drainBank])
  have h₃' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.drain .resetCount 0) (putCounter v (false,none)) T)
      (sourceConfig (.drain .maskAddress 0) (putIO (putCounter v (false,none)) none)
        (Function.update S .resetCount [])) (input.length^2+3*input.length+3) := by
    simpa only [T,afterDrain,drainBank,Function.update_idem,List.length_replicate] using h₃
  have h₄ := setup_drain .maskAddress (putIO (putCounter v (false,none)) none)
    (Function.update S .resetCount []) address (by simp [drainBank,ha])
  have h₄' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.drain .maskAddress 0) (putIO (putCounter v (false,none)) none)
        (Function.update S .resetCount []))
      (sourceConfig .maskInitialize (putIO (putCounter v (false,none)) none)
        (Function.update (Function.update S .resetCount []) (.operand 0) []))
      (address.length^2+3*address.length+3) := by
    simpa only [afterDrain,drainBank,setup_put_put_io] using h₄
  have he := ((h₁.trans h₂).trans h₃').trans h₄'
  apply he.mono
  nlinarith only [Nat.zero_le input.length,Nat.zero_le address.length,
    Nat.zero_le (input.length^2),Nat.zero_le (address.length^2),
    Nat.zero_le (input.length*address.length)]

def resetCorrectedQuantum (n : ℕ) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bit : Bool) :
    Operator (HybridController.Dimension n) :=
  let measured := conjBranch (HybridController.measuredProjector n (S (.operand 0)) bit) X
  if bit then conjBranch (HybridController.knownMatrix n .x (fun i => S (.operand i))) measured
  else measured

def resetCorrectionTicks (bit : Bool) : ℕ := if bit then 2 else 1

def resetCorrectionReceipt {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bit : Bool) :
    HybridController.Execution (Fintype.card Label) (Fintype.card Bank) n :=
  ⟨samplerConfig (.increment .resetAddress .carry) (putIO v (some bit)) S
      (resetCorrectedQuantum n S X bit),
    {classical := resetCorrectionTicks bit,measurements := 1,gates := if bit then 1 else 0},
    [.measure (S (.operand 0)) bit] ++
      if bit then [.known .x (fun i => S (.operand i))] else []⟩

/-- The true branch pays its conditional X before the common address increment.
The continuation uses different residual fuel on the two branches. -/
theorem reset_correction_continuation {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (fuel : ℕ) (hf : 2 ≤ fuel) :
    HybridController.run lowered B fuel (samplerConfig .resetMeasure v S X) =
      [false,true].flatMap (fun bit =>
        (HybridController.run lowered B (fuel-resetCorrectionTicks bit)
          (resetCorrectionReceipt v S X bit).last).map
            (HybridController.Frontier.appendReceipt (resetCorrectionReceipt v S X bit))) := by
  conv_lhs => rw [show fuel = (fuel-1)+1 by omega,HybridController.run,reset_measure_step]
  simp only [List.flatMap_map,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  congr 1
  change (HybridController.run lowered B (fuel-1)
    (samplerConfig .resetX (putIO v (some true)) S
      (conjBranch (HybridController.measuredProjector n (S (.operand 0)) true) X))).map _ = _
  have he : fuel-1 = (fuel-2)+1 := by omega
  rw [he,HybridController.run,reset_x_step]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map,Function.comp_def]
  congr 1
  funext rest
  cases rest with
  | mk last price events =>
    simp [HybridController.Frontier.appendReceipt,controllerMeasureReceipt,
      resetCorrectionReceipt,resetCorrectionTicks,resetCorrectedQuantum,
      HybridController.Charge.add]
    omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController

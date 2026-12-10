import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSamplingExecution
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Paid remaining-attempt decrement and normalization. The terminal-failure
choice is reached before another reset, preserving its actual quantum state. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing

open scoped Classical

theorem remaining_test_nil (v : Local) (S : Store) (hs : S .remaining=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .remainingTest v S)
      (sourceConfig (terminalEntry false) (putIO v none) S) 3 := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,putIO,hs]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,putIO,hs]

theorem remaining_test_cons (v : Local) (S : Store) (bit : Bool) (tail : Bits)
    (hs : S .remaining=bit::tail) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .remainingTest v S)
      (sourceConfig trialEntry (putIO v (some bit)) S) (2*tail.length+5) := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,putIO,hs]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,putIO,hs]
    omega

/-- The full-width decrement result is normalized by the real three-stage
routine; replacing that output with canonical bits is not a host operation. -/
theorem remaining_decrement_normalize (v : Local) (S : Store) (input : Bits)
    (count : ℕ) (hs : S .remaining=input) (ht : S .counterTemporary=[])
    (htrim : S .trim=[]) (hcount : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=count+1) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.decrement .remaining .borrow) v S)
      (sourceConfig .remainingTest (putIO (putCounter v (true,none)) none)
        (Function.update S .remaining count.bits)) (110*(1+input.length)^2) := by
  obtain ⟨out,hlen,hvalue,hdec⟩ := sampling_counter_positive .remaining v S input hs ht
    (by omega)
  have hv : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue out=count := by omega
  have hnorm := sampling_normalize .remaining (putCounter v (true,none))
    (Function.update S .remaining out) out (by simp [normalizeBank])
    (by simp [htrim])
  have he := hdec.trans hnorm
  simpa only [afterDecrement,afterNormalize,normalizeBank,hv,Function.update_idem,hlen,
    show 10*(1+input.length)^2+100*(1+input.length)^2=110*(1+input.length)^2 by omega]
    using he

/-- On the last failed attempt, the actual next continuation is terminal
cleanup. It performs no extra reset or quantum operation. -/
theorem remaining_last_failure (v : Local) (S : Store) (input : Bits)
    (hs : S .remaining=input) (ht : S .counterTemporary=[])
    (htrim : S .trim=[]) (hcount : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=1) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.decrement .remaining .borrow) v S)
      (sourceConfig (terminalEntry false) (putIO (putCounter v (true,none)) none)
        (Function.update S .remaining [])) (110*(1+input.length)^2+3) := by
  have hdec := remaining_decrement_normalize v S input 0 hs ht htrim hcount
  have htest := remaining_test_nil (putIO (putCounter v (true,none)) none)
    (Function.update S .remaining []) (by simp)
  simpa only [Nat.zero_bits,setup_put_put_io] using hdec.trans htest

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController

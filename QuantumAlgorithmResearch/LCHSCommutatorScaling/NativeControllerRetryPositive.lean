import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerRetry
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! The positive remaining-count branch really peeks the canonical counter
and returns to dirty trial cleanup. The original cap tape is unchanged. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing

open scoped Classical

theorem remaining_test_positive (v : Local) (S : Store) (count : ℕ)
    (hs : S .remaining=count.bits) (hc : 0 < count) :
    ∃ u,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .remainingTest v S)
      (sourceConfig trialEntry u S) (2*count.bits.length+3) := by
  cases hbits : count.bits with
  | nil =>
    have hv := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits count
    rw [hbits] at hv
    change 0=count at hv
    omega
  | cons bit tail =>
    refine ⟨putIO v (some bit),?_⟩
    have he := remaining_test_cons v S bit tail (hs.trans hbits)
    simpa only [hbits,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using he

/-- Both decrement and canonicalization precede the retry decision. This
lemma is applicable only when another attempt remains after that decrement. -/
theorem remaining_retry_execution (v : Local) (S : Store) (input : Bits) (count : ℕ)
    (hs : S .remaining=input) (ht : S .counterTemporary=[])
    (htrim : S .trim=[]) (hcount : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=count+1)
    (hc : 0 < count) :
    ∃ u,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.decrement .remaining .borrow) v S)
      (sourceConfig trialEntry u (Function.update S .remaining count.bits))
      (110*(1+input.length)^2+(2*count.bits.length+3)) := by
  have hdec := remaining_decrement_normalize v S input count hs ht htrim hcount
  obtain ⟨u,htest⟩ := remaining_test_positive (putIO (putCounter v (true,none)) none)
    (Function.update S .remaining count.bits) count (by simp) hc
  exact ⟨u,hdec.trans htest⟩

theorem remaining_retry_preserves_cap (S : Store) (count : ℕ) :
    Function.update S .remaining count.bits .cap=S .cap := by simp

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController

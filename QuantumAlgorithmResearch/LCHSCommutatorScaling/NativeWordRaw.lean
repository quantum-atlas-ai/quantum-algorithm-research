import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordModel
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! One fixed raw implementation of the frozen native stack program. The
actual complete source run and its costs remain obligations of the caller. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
open Turing


theorem raw_implementation :
    ∃ (q₀ : ℕ) (N : TM0.Machine (Option Bool) (Fin (q₀+1))) (K : ℕ),
    0<K ∧ ∀ (input output : Bits) (steps : ℕ) (v : NativeWordMachine.Local)
      (H C L : ℕ),
    1≤H →
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeWordMachine.program steps
      (TM2.init NativeWordMachine.Bank.input input.reverse)=
        some (NativeWordMachine.final output v) →
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeWordMachine.program steps
      (TM2.init NativeWordMachine.Bank.input input.reverse)≤C*H^12 →
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock NativeWordMachine.program steps
      (TM2.init NativeWordMachine.Bank.input input.reverse)≤C*H^12 →
    1+input.length+output.length≤L*H →
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs N input output (K*(C+2*L^2)*H^12) (K*(C+2*L^2)*H^12) := by
  obtain ⟨q₀,N,K,hK,hcompiler⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler_separate
    NativeWordMachine.program NativeWordMachine.Bank.input NativeWordMachine.outputBank
  refine ⟨q₀,N,K,hK,?_⟩
  intro input output steps v H C L hH hrun hclock hmax hio
  have hr := hcompiler input output steps v hrun
  have hi : 1+input.length≤L*H := by omega
  have ho : 1+output.length≤L*H := by omega
  have hp : H^2≤H^12 := Nat.pow_le_pow_right hH (by decide)
  have hinput : (1+input.length)^2≤L^2*H^12 := by
    calc
      _ ≤ (L*H)^2 := Nat.pow_le_pow_left hi 2
      _ = L^2*H^2 := by ring
      _ ≤ L^2*H^12 := Nat.mul_le_mul_left _ hp
  have houtput : (1+output.length)^2≤L^2*H^12 := by
    calc
      _ ≤ (L*H)^2 := Nat.pow_le_pow_left ho 2
      _ = L^2*H^2 := by ring
      _ ≤ L^2*H^12 := Nat.mul_le_mul_left _ hp
  apply runs_mono hr
  · calc
      _ ≤ K*((C+2*L^2)*H^12) := Nat.mul_le_mul_left K (by nlinarith)
      _ = _ := by ring
  · calc
      _ ≤ K*((C+2*L^2)*H^12) := Nat.mul_le_mul_left K (by nlinarith)
      _ = _ := by ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord

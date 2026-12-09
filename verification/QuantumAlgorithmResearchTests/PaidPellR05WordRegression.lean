import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05Word
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution

namespace QuantumAlgorithmResearchTests.PaidPellR05WordRegression
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
 ∀ a b c, Runs M (natBits a++(natBits b++natBits c))
  (FiniteAlgorithmContract.wordBits
   (LocalMacroCompiler.onWire (0:Fin 1)
    (List.replicate a OneQubitOpcode.rz++(List.replicate b OneQubitOpcode.ry++List.replicate c OneQubitOpcode.rz))))
  (coef*PaidPellR05Word.sizeBudget a b c) (coef*PaidPellR05Word.sizeBudget a b c) :=
 PaidPellR05Word.raw_word
example : PaidPellR05Word.output 0 0 0=natBits 0 := rfl
example : PaidPellR05Word.output 1 1 1=natBits 3++
 (natBits 2++(natBits 0++natBits 0))++
 (natBits 0++(natBits 0++natBits 0))++
 (natBits 2++(natBits 0++natBits 0)) := by decide
example (a b c : ℕ) : (PaidPellR05Word.word a b c).length=a+b+c := PaidPellR05Word.word_length a b c
example (a b c : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellR05Word.program
 (TM2.init PaidPellR05Word.rawSlot (natBits a++(natBits b++natBits c)).reverse)
 ⟨none,default,PaidPellR05Word.finalState a b c⟩ (PaidPellR05Word.budget a b c) :=
 PaidPellR05Word.source_exec a b c
end QuantumAlgorithmResearchTests.PaidPellR05WordRegression

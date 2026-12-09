import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05WireWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing

open QuantumAlgorithmResearch.QuantumMaxCutConstructive FixedGateExecution
namespace QuantumAlgorithmResearchTests.PaidPellR05WireWordRegression

example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
 ∀ (n : ℕ) (w : Fin n) a b c, Runs M (natBits w.val++(natBits a++(natBits b++natBits c)))
 (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w
   (List.replicate a OneQubitOpcode.rz++(List.replicate b OneQubitOpcode.ry++List.replicate c OneQubitOpcode.rz))))
 (coef*PaidPellR05WireWord.sizeBudget w.val a b c) (coef*PaidPellR05WireWord.sizeBudget w.val a b c) :=
 PaidPellR05WireWord.raw_wire_word

example : PaidPellR05WireWord.output 7 0 0 0=natBits 0 := rfl
example : PaidPellR05WireWord.output 2 1 1 0=natBits 2++
 ((natBits 2++(natBits 2++natBits 0))++(natBits 0++(natBits 2++natBits 0))) := by decide
example {n : ℕ} (w : Fin n) (a b c : ℕ) :
 PaidPellR05WireWord.output w.val a b c=FiniteAlgorithmContract.wordBits
  (LocalMacroCompiler.onWire w (PaidPellR05Word.codes a b c)) :=
 PaidPellR05WireWord.output_eq_wordBits w a b c
example (w a b c : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellR05WireWord.program
 (TM2.init PaidPellR05WireWord.rawSlot (natBits w++(natBits a++(natBits b++natBits c))).reverse)
 ⟨none,default,PaidPellR05WireWord.finalState (natBits w) a b c⟩ (PaidPellR05WireWord.budget w a b c) :=
 PaidPellR05WireWord.source_exec w a b c

end QuantumAlgorithmResearchTests.PaidPellR05WireWordRegression

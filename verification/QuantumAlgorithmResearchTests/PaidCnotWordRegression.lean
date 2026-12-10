import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCnotWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

namespace QuantumAlgorithmResearchTests.PaidCnotWordRegression

def cnotObserved (steps : ℕ) (x : Bits) : Option (Bool × Bits × Bool) :=
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidCnotWord.program steps (PaidCnotWord.initial x)).map (fun c =>
    (c.l.isNone,c.stk PaidCnotWord.outputSlot,
      decide (∀ s : PaidCnotWord.Slot, s ≠ PaidCnotWord.outputSlot → c.stk s = [])))

set_option maxRecDepth 100000 in
example : cnotObserved 14 [] =
    some (true,[true,true,true,false,true,true,true,true,false,true],true) := by decide

set_option maxRecDepth 100000 in
example : cnotObserved 18 [true,false] =
    some (true,[false,true,true,true,true,false,true,true,true,true,false,true],true) := by decide

end QuantumAlgorithmResearchTests.PaidCnotWordRegression

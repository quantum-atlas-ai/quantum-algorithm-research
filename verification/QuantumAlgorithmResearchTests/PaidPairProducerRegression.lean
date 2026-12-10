import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairProducer
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

namespace QuantumAlgorithmResearchTests.PaidPairProducerRegression

-- Halting immediately leaves the child tape unchanged. These finite executions
-- check actual empty and nonempty producer words, not a universal child contract.
def pairIdentity : TM0.Machine Symbol (Fin 1) := fun _ _ => none
def pairObserved (steps : ℕ) (a b : Bits) : Option (Bool × Bits × Bool) :=
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (PaidPairProducer.program pairIdentity pairIdentity) steps
    (PaidPairProducer.initial a b)).map (fun c =>
      (c.l.isNone,c.stk PaidPairProducer.outputSlot,
        decide (∀ s : PaidPairProducer.Slot, s ≠ PaidPairProducer.outputSlot → c.stk s = [])))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
example : pairObserved 66 [] [] = some (true,[false],true) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
example : pairObserved 174 [true,false] [false,true] =
    some (true,[true,false,false,true,true,false,false,true,true],true) := by decide

end QuantumAlgorithmResearchTests.PaidPairProducerRegression

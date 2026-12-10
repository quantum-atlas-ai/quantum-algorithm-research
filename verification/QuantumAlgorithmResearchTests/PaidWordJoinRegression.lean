import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

namespace QuantumAlgorithmResearchTests.PaidWordJoinRegression

-- A concrete machine for the two zero headers: erase the second zero and
-- return the head to the first. It is not a general addition machine.
def zeroAdder : TM0.Machine Symbol (Fin 4) := fun s _ =>
  match s.val with
  | 0 => some (1, .move Dir.right)
  | 1 => some (2, .write none)
  | 2 => some (3, .move Dir.left)
  | _ => none

def observed (steps : ℕ) (p q : Bits) : Option (Bool × Bits) :=
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (PaidWordJoin.program zeroAdder) steps
    (PaidWordJoin.initial 0 p 0 q)).map (fun c => (c.l.isNone,c.stk PaidWordJoin.outputSlot))

def scratchEmpty (steps : ℕ) (p q : Bits) : Option Bool :=
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (PaidWordJoin.program zeroAdder) steps
    (PaidWordJoin.initial 0 p 0 q)).map
      (fun c => decide (∀ s : PaidWordJoin.Slot, s ≠ PaidWordJoin.outputSlot → c.stk s = []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
example : observed 85 [] [] = some (true,[false]) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
example : observed 127 [true,false] [false,true] =
    some (true,[true,false,false,true,false]) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
example : scratchEmpty 127 [true,false] [false,true] = some true := by decide

end QuantumAlgorithmResearchTests.PaidWordJoinRegression

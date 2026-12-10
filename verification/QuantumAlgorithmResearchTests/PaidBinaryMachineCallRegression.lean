import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The identity consumer discharges the called execution internally: arbitrary
-- physical left/right words really pass through the four paid transfers.
example (left right : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidBinaryMachineCall.program identityMachine)
      (PaidBinaryMachineCall.initial left right)
      ⟨none, default, PaidBinaryMachineCall.finalState (left ++ right)⟩
      (PaidBinaryMachineCall.budget left right 0) :=
  PaidBinaryMachineCall.source_exec identityMachine left right (left ++ right)
    0 (left ++ right).length (identity_runs (left ++ right))

example (left right : Bits) :
    (PaidBinaryMachineCall.initial (q := 0) left right).stk PaidBinaryMachineCall.leftSlot =
      left.reverse := rfl

-- Empty input on either side is still covered by the same fixed caller.
example : PaidBinaryMachineCall.budget [] [] 0 = 10064 := rfl

example : PaidBinaryMachineCall.finalState [true, false, false]
    PaidBinaryMachineCall.outputSlot = [false, false, true] := rfl

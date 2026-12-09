import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixScoreBankRouting
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Side false is the target; side true is the candidate. The final coordinate
-- bit selects imaginary rather than real, without copying either input.
example (row col imag : Bool) :
    MatrixScoreBankRouting.inputSlot (false, row, col, imag) =
      .leaf row col (.subtraction imag .source) := rfl
example (row col imag : Bool) :
    MatrixScoreBankRouting.inputSlot (true, row, col, imag) =
      .leaf row col (.subtraction imag (.negation .source)) := rfl

example (bank : MatrixCodec.Bank) :
    MatrixScoreBankRouting.decode (MatrixScoreBankRouting.inputSlot bank) = some bank :=
  MatrixScoreBankRouting.decode_inputSlot bank
example {slot : PaidSquaredScore.Slot} {bank : MatrixCodec.Bank}
    (h : MatrixScoreBankRouting.decode slot = some bank) :
    MatrixScoreBankRouting.inputSlot bank = slot := MatrixScoreBankRouting.decode_some h
example : Function.Injective MatrixScoreBankRouting.inputSlot :=
  MatrixScoreBankRouting.inputSlot_injective

example (A B : MatrixCodec.Matrix) (bank : MatrixCodec.Bank) :
    (PaidSquaredScore.initial A B).stk (MatrixScoreBankRouting.inputSlot bank) =
      (RedundantGridTable.encode (MatrixCodec.coordinate (if bank.1 then B else A)
        bank.2.1 bank.2.2.1 bank.2.2.2)).reverse :=
  MatrixScoreBankRouting.initial_bank A B bank
example (A B : MatrixCodec.Matrix) (slot : PaidSquaredScore.Slot)
    (h : MatrixScoreBankRouting.decode slot = none) :
    (PaidSquaredScore.initial A B).stk slot = [] :=
  MatrixScoreBankRouting.initial_outside A B slot h
example (A B : MatrixCodec.Matrix) (bank : MatrixCodec.Bank) :
    PaidSquaredScore.finalState A B (MatrixScoreBankRouting.inputSlot bank) =
      (PaidSquaredScore.initial A B).stk (MatrixScoreBankRouting.inputSlot bank) := by
  rw [MatrixScoreBankRouting.preserved_bank, MatrixScoreBankRouting.initial_bank]

-- Neither the computed result nor a later arithmetic workspace is an input.
example : MatrixScoreBankRouting.decode PaidSquaredScore.outputSlot = none := rfl
example : MatrixScoreBankRouting.decode
    (.leaf false false (.subtraction false (.negation .output))) = none := rfl

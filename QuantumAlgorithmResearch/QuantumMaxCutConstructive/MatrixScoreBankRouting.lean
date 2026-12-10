import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixCodec
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSquaredScore
set_option backward.isDefEq.respectTransparency false
/-! The sixteen actual fraction sources of the squared-score program.
This routing identifies existing physical banks; it creates no tape copies.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixScoreBankRouting

def inputSlot (bank : MatrixCodec.Bank) : PaidSquaredScore.Slot :=
  .leaf bank.2.1 bank.2.2.1 (.subtraction bank.2.2.2
    (if bank.1 then PaidFractionSubtraction.sourceYSlot else PaidFractionSubtraction.sourceXSlot))

def decode : PaidSquaredScore.Slot → Option MatrixCodec.Bank
  | .leaf row col (.subtraction imag .source) => some (false, row, col, imag)
  | .leaf row col (.subtraction imag (.negation .source)) => some (true, row, col, imag)
  | _ => none

theorem decode_inputSlot (bank : MatrixCodec.Bank) : decode (inputSlot bank) = some bank := by
  rcases bank with ⟨side, row, col, imag⟩
  cases side <;> rfl

theorem decode_some {slot : PaidSquaredScore.Slot} {bank : MatrixCodec.Bank}
    (h : decode slot = some bank) : inputSlot bank = slot := by
  cases slot with
  | rowAdd row k => simp [decode] at h
  | final k => simp [decode] at h
  | leaf row col k =>
    cases k with
    | entry k => simp [decode] at h
    | subtraction imag k =>
      cases k with
      | negation k =>
        cases k with
        | source =>
          simp only [decode, Option.some.injEq] at h
          subst bank
          rfl
        | reader | markers | payload | value | temp | first | output => simp [decode] at h
      | source =>
        simp only [decode, Option.some.injEq] at h
        subst bank
        rfl
      | addition k | restore | staging | first | temp k => simp [decode] at h

theorem inputSlot_injective : Function.Injective inputSlot := by
  intro a b h
  have hh := congrArg decode h
  simpa only [decode_inputSlot, Option.some.injEq] using hh

theorem initial_bank (A B : MatrixCodec.Matrix) (bank : MatrixCodec.Bank) :
    (PaidSquaredScore.initial A B).stk (inputSlot bank) =
      (RedundantGridTable.encode (MatrixCodec.bankValue A B bank)).reverse := by
  rcases bank with ⟨side, row, col, imag⟩
  cases side <;> cases imag <;> rfl

theorem initial_outside (A B : MatrixCodec.Matrix) (slot : PaidSquaredScore.Slot)
    (h : decode slot = none) : (PaidSquaredScore.initial A B).stk slot = [] := by
  cases slot with
  | rowAdd row k => rfl
  | final k => rfl
  | leaf row col k =>
    cases k with
    | entry k => rfl
    | subtraction imag k =>
      cases k with
      | negation k =>
        cases k with
        | source => simp [decode] at h
        | reader | markers | payload | value | temp | first | output => rfl
      | source => simp [decode] at h
      | addition k | restore | staging | first | temp k => rfl

theorem preserved_bank (A B : MatrixCodec.Matrix) (bank : MatrixCodec.Bank) :
    PaidSquaredScore.finalState A B (inputSlot bank) =
      (RedundantGridTable.encode (MatrixCodec.bankValue A B bank)).reverse := by
  rcases bank with ⟨side, row, col, imag⟩
  cases side
  · exact PaidSquaredScore.source_preserved A B row col imag
  · exact PaidSquaredScore.candidate_preserved A B row col imag

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixScoreBankRouting

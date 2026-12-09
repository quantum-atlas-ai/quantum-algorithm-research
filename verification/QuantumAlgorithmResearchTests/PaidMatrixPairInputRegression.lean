import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixPairInput
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The sole initial bank contains both complete original codecs. No parsed
-- coordinate, field header or separately initialized bank is a premise.
example (A B : RedundantPellSelection.Qubit) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidMatrixPairInput.program
      (TM2.init PaidMatrixPairInput.rawSlot (MatrixCodec.encode A++MatrixCodec.encode B).reverse)
      ⟨none,default,fun k => match k with
        | .bank (side,row,col,imag) => (RedundantGridTable.encode
            (MatrixCodec.coordinate (if side then B else A) row col imag)).reverse
        | _ => []⟩
      (50000*(1+(MatrixCodec.encode A++MatrixCodec.encode B).length)^2) :=
by
  have h := PaidMatrixPairInput.source_exec A B
  have hf : PaidMatrixPairInput.finalState A B = fun k => match k with
      | .bank (side,row,col,imag) => (RedundantGridTable.encode
          (MatrixCodec.coordinate (if side then B else A) row col imag)).reverse
      | _ => [] := by
    funext k
    cases k with
    | bank k => rcases k with ⟨side,row,col,imag⟩; rfl
    | _ => rfl
  rw [hf] at h
  exact h

-- Source/candidate and real/imaginary conventions match all sixteen banks.
example (A B : RedundantPellSelection.Qubit) (side row col imag : Bool) :
    PaidMatrixPairInput.finalState A B (PaidMatrixPairInput.bankSlot side row col imag) =
      (RedundantGridTable.encode (MatrixCodec.coordinate (if side then B else A) row col imag)).reverse :=
  PaidMatrixPairInput.output A B side row col imag
example (A B : RedundantPellSelection.Qubit) :
    PaidMatrixPairInput.finalState A B (PaidMatrixPairInput.bankSlot false true false false) =
      (RedundantGridTable.encode (A 1 0).1).reverse := rfl
example (A B : RedundantPellSelection.Qubit) :
    PaidMatrixPairInput.finalState A B (PaidMatrixPairInput.bankSlot true false true true) =
      (RedundantGridTable.encode (B 0 1).2).reverse := rfl

-- Every parser byproduct is physically empty at default finite control.
example (A B : RedundantPellSelection.Qubit) : PaidMatrixPairInput.finalState A B .raw = [] := rfl
example (A B : RedundantPellSelection.Qubit) : PaidMatrixPairInput.finalState A B .reader = [] := rfl
example (A B : RedundantPellSelection.Qubit) : PaidMatrixPairInput.finalState A B .value = [] := rfl
example (A B : RedundantPellSelection.Qubit) : PaidMatrixPairInput.finalState A B .markers = [] := rfl
example (A B : RedundantPellSelection.Qubit) : PaidMatrixPairInput.finalState A B .payload = [] := rfl
example (A B : RedundantPellSelection.Qubit) : PaidMatrixPairInput.finalState A B .temporary = [] := rfl
example (A B : RedundantPellSelection.Qubit) : PaidMatrixPairInput.budget A B ≤
    50000*(1+(MatrixCodec.pairInput A B).length)^2 := PaidMatrixPairInput.budget_bound A B
example : Fintype PaidMatrixPairInput.Slot := inferInstance
example : Fintype PaidMatrixPairInput.Label := inferInstance
example : Fintype PaidMatrixPairInput.Local := inferInstance

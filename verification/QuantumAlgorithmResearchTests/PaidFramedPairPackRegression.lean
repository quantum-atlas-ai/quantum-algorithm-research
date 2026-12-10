import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFramedPairPack
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Both actual reversed words are the only supplied tapes. Their framing
-- header is measured and emitted during the same execution.
example (left right : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFramedPairPack.program
      ⟨some default,default,Function.update (Function.update (fun _=>[])
        PaidFramedPairPack.leftSlot left.reverse) PaidFramedPairPack.rightSlot right.reverse⟩
      ⟨none,default,Function.update (fun _=>[]) PaidFramedPairPack.outputSlot (framed left++right).reverse⟩
      (100000*(1+left.length+right.length)^3) := by
  have h:=PaidFramedPairPack.source_exec left right
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFramedPairPack.program
    ⟨some default,default,(PaidFramedPairPack.initial left right).stk⟩ _ _ at h
  rw [PaidFramedPairPack.initial_state] at h
  exact h

example {left right : Bits} {L R : ℕ} (hl : left.length≤L) (hr : right.length≤R) :
    PaidFramedPairPack.budget left right≤100000*(1+L+R)^3 :=
  PaidFramedPairPack.budget_bound_lengths hl hr
example (left : Bits) : (framed left).length≤3*left.length+1 := PaidFramedPairPack.framed_length_bound left
example : framed ([] : Bits)++[] = [false] := rfl
example : framed ([] : Bits)++[true,false] = [false,true,false] := rfl
example (left right : Bits) : PaidFramedPairPack.finalState left right .left=[] := by
  simp [PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot]
example (left right : Bits) : PaidFramedPairPack.finalState left right .right=[] := by
  simp [PaidFramedPairPack.finalState,PaidFramedPairPack.outputSlot]
example : Fintype PaidFramedPairPack.Slot := inferInstance
example : Fintype PaidFramedPairPack.Label := inferInstance

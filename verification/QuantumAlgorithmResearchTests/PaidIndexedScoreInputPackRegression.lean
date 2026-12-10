import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidIndexedScoreInputPack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.IndexedScoreResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Only four actual reversed banks enter. No concatenated input is supplied.
example (target precision coordinates sign : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidIndexedScoreInputPack.program
      ⟨some default,default,
        Function.update (Function.update (Function.update (Function.update (fun _=>[])
          PaidIndexedScoreInputPack.targetSlot target.reverse)
          PaidIndexedScoreInputPack.precisionSlot precision.reverse)
          PaidIndexedScoreInputPack.coordinatesSlot coordinates.reverse)
          PaidIndexedScoreInputPack.signSlot sign.reverse⟩
      ⟨none,default,Function.update (fun _=>[]) PaidIndexedScoreInputPack.outputSlot
        (target++(sign++(precision++coordinates))).reverse⟩
      (200*(1+target.length+precision.length+coordinates.length+sign.length)^2) := by
  have h:=PaidIndexedScoreInputPack.source_exec target precision coordinates sign
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidIndexedScoreInputPack.program
    ⟨some default,default,(PaidIndexedScoreInputPack.initial target precision coordinates sign).stk⟩ _ _ at h
  rw [PaidIndexedScoreInputPack.initial_state] at h
  exact h

-- The same fixed source physically constructs the original indexed-score ABI.
example (A : MatrixCodec.Matrix) (b : Bool) (k r s t : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidIndexedScoreInputPack.program
      (PaidIndexedScoreInputPack.initial (MatrixCodec.encode A) (natBits k)
        (natBits r++(natBits s++natBits t)) [b])
      ⟨none,default,Function.update (fun _=>[]) PaidIndexedScoreInputPack.outputSlot
        (IndexedScoreResources.input A b k r s t).reverse⟩
      (PaidIndexedScoreInputPack.budget (MatrixCodec.encode A) (natBits k)
        (natBits r++(natBits s++natBits t)) [b]) :=
  PaidIndexedScoreInputPack.source_exec _ _ _ _

example : PaidIndexedScoreInputPack.outputWord [] [] [] []=[] := rfl
example (b : Bool) : PaidIndexedScoreInputPack.outputWord [] (natBits 0)
    (natBits 0++(natBits 1++natBits 0)) [b]=[b]++(natBits 0++(natBits 0++(natBits 1++natBits 0))) := rfl
example : PaidIndexedScoreInputPack.outputWord [true] [false] [true,false] [false]=[true,false,false,true,false] := rfl
example : PaidIndexedScoreInputPack.outputWord [] [] [] [true]=[true] := rfl
example : PaidIndexedScoreInputPack.outputWord [] [] [] [false]=[false] := rfl
example (target precision coordinates sign : Bits) :
    PaidIndexedScoreInputPack.finalState target precision coordinates sign .buffer=[] := by
  simp [PaidIndexedScoreInputPack.finalState,PaidIndexedScoreInputPack.outputSlot]
example {target precision coordinates sign : Bits} {T P C S : ℕ}
    (ht : target.length≤T) (hp : precision.length≤P) (hc : coordinates.length≤C) (hs : sign.length≤S) :
    PaidIndexedScoreInputPack.budget target precision coordinates sign≤200*(1+T+P+C+S)^2 :=
  PaidIndexedScoreInputPack.budget_bound_lengths ht hp hc hs
example : Finite PaidIndexedScoreInputPack.Local := inferInstance

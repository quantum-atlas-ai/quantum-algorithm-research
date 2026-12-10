import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanStatePack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The pending reader is FORWARD. Context, precision and old record are the
-- three actual reversed banks; no framed context or combined tail is supplied.
example (context precision record pending : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellScanStatePack.program
      ⟨some default,default,
        Function.update (Function.update (Function.update (Function.update (fun _=>[])
          PaidPellScanStatePack.contextSlot context.reverse)
          PaidPellScanStatePack.precisionSlot precision.reverse)
          PaidPellScanStatePack.recordSlot record.reverse)
          PaidPellScanStatePack.readerSlot pending⟩
      ⟨none,default,Function.update (fun _=>[]) PaidPellScanStatePack.outputSlot
        (framed context++(precision++(record++pending))).reverse⟩
      (100000*(1+context.length+precision.length+record.length+pending.length)^3) := by
  have h:=PaidPellScanStatePack.source_exec context precision record pending
  change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellScanStatePack.program
    ⟨some default,default,(PaidPellScanStatePack.initial context precision record pending).stk⟩ _ _ at h
  rw [PaidPellScanStatePack.initial_state] at h
  exact h

-- Exact canonical State ABI, including its original cached score and pending
-- enumeration words. They are physically assembled by the same fixed source.
example (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellScanStatePack.program
      (PaidPellScanStatePack.initial (MatrixCodec.encode A) (natBits k)
        (PellScoredScanState.record k A s.incumbent) (PellScoredScanState.pendingWord s.pending))
      ⟨none,default,Function.update (fun _=>[]) PaidPellScanStatePack.outputSlot
        (PellScoredScanState.encode k A s).reverse⟩
      (PaidPellScanStatePack.budget (MatrixCodec.encode A) (natBits k)
        (PellScoredScanState.record k A s.incumbent) (PellScoredScanState.pendingWord s.pending)) :=
  PaidPellScanStatePack.source_exec _ _ _ _

example : PaidPellScanStatePack.outputWord [] [] [] []=[false] := rfl
example (context precision record : Bits) : PaidPellScanStatePack.outputWord context precision record []=
    framed context++(precision++record) := by simp [PaidPellScanStatePack.outputWord]
example (pending : Bits) : (PaidPellScanStatePack.initial [] [] [] pending).stk PaidPellScanStatePack.readerSlot=pending := rfl
example (context precision record pending : Bits) :
    PaidPellScanStatePack.finalState context precision record pending PaidPellScanStatePack.contextSlot=[] := by
  simp [PaidPellScanStatePack.finalState,PaidPellScanStatePack.contextSlot,PaidPellScanStatePack.outputSlot]
example (context precision record pending : Bits) :
    PaidPellScanStatePack.finalState context precision record pending PaidPellScanStatePack.readerSlot=[] := by
  simp [PaidPellScanStatePack.finalState,PaidPellScanStatePack.readerSlot,PaidPellScanStatePack.outputSlot]
example {context precision record pending : Bits} {C K R P : ℕ}
    (hc : context.length≤C) (hk : precision.length≤K) (hr : record.length≤R) (hp : pending.length≤P) :
    PaidPellScanStatePack.budget context precision record pending≤100000*(1+C+K+R+P)^3 :=
  PaidPellScanStatePack.budget_bound_lengths hc hk hr hp
example : Finite PaidPellScanStatePack.Local := inferInstance

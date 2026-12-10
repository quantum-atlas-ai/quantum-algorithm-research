import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellMeshLoopInput
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Sole original r/q/c fields, with no initialized banks or framing header.
example (r q c : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellMeshLoopInput.program
  (TM2.init PaidPellMeshLoopInput.rawSlot (natBits r++(natBits q++natBits c)).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidPellMeshLoopInput.outputSlot
   (natBits r++framed (natBits q++(natBits c++natBits 0))).reverse⟩
  (PaidPellMeshLoopInput.budget r q c) :=
 PaidPellMeshLoopInput.source_exec r q c
example (r q c : ℕ) : PaidPellMeshLoopInput.budget r q c ≤
 1000000*(1+(natBits r++(natBits q++natBits c)).length)^3 :=
 PaidPellMeshLoopInput.budget_bound r q c

-- One fixed machine physically appends zero, frames the actual triple and
-- prepends the actual count. No seed, frame or subroutine run is supplied.
example :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ r q c : ℕ,
  Runs M (natBits r++(natBits q++natBits c))
   (natBits r++framed (natBits q++(natBits c++natBits 0)))
   (coef*(1+(natBits r++(natBits q++natBits c)).length)^3)
   (coef*(1+(natBits r++(natBits q++natBits c)).length)^3) :=
 PaidPellMeshLoopInput.raw_prepare

example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellMeshLoopInput.program
 (PaidPellMeshLoopInput.initial 0 0 0)
 ⟨none,default,PaidPellMeshLoopInput.finalState 0 0 0⟩
 (PaidPellMeshLoopInput.budget 0 0 0) := PaidPellMeshLoopInput.source_exec 0 0 0
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellMeshLoopInput.program
 (PaidPellMeshLoopInput.initial 3 5 2)
 ⟨none,default,Function.update (fun _=>[]) PaidPellMeshLoopInput.outputSlot
  (natBits 3++framed (natBits 5++(natBits 2++natBits 0))).reverse⟩
 (PaidPellMeshLoopInput.budget 3 5 2) := PaidPellMeshLoopInput.source_exec 3 5 2

-- The first field is the count; the second and third become q/c in the frame.
example (r q c : ℕ) : PaidPellMeshLoopInput.output r q c=
 natBits r++framed (natBits q++(natBits c++natBits 0)) := rfl
example (r q c : ℕ) :
 PaidPellMeshLoopInput.finalState r q c (.front (.field 0))=[] ∧
 PaidPellMeshLoopInput.finalState r q c (.front (.field 1))=[] ∧
 PaidPellMeshLoopInput.finalState r q c (.front (.field 2))=[] ∧
 PaidPellMeshLoopInput.finalState r q c .seed=[] ∧
 PaidPellMeshLoopInput.finalState r q c (.inner .output)=[] ∧
 PaidPellMeshLoopInput.finalState r q c (.frame .output)=[] := by
 simp [PaidPellMeshLoopInput.finalState,PaidPellMeshLoopInput.outputSlot,PaidIndexedScoreInputPack.outputSlot]
example : Fintype PaidPellMeshLoopInput.Slot := inferInstance
example : Fintype PaidPellMeshLoopInput.Label := inferInstance
example : Fintype PaidPellMeshLoopInput.Local := inferInstance

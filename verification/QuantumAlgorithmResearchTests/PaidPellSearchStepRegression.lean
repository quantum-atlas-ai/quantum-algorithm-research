import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchStep
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- All four fields are runtime input; no Pell-trajectory invariant is assumed.
example (x : PellSearchData.State) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellSearchStep.program
  (TM2.init PaidPellSearchStep.rawSlot
   (natBits x.threshold++(natBits x.index++(natBits x.first++natBits x.second))).reverse)
  ⟨none,default,PaidPellSearchStep.finalState x⟩
  (10000000*(1+(natBits x.threshold++(natBits x.index++(natBits x.first++natBits x.second))).length)^2) :=
 PaidPellSearchStep.source_exec x

example (x : PellSearchData.State) :
 PaidPellSearchStep.finalState x PaidPellSearchStep.outputSlot =
 (PellSearchData.encode (if x.threshold≤x.second then x
  else ⟨x.threshold,x.index+1,x.first+2*x.second,x.first+x.second⟩)).reverse :=
 PaidPellSearchStep.output x

-- The machine and coefficient are fixed before every arbitrary original state.
example :
 ∃ (q H : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<H ∧
 ∀ x : PellSearchData.State,
 Runs M (PellSearchData.encode x) (PellSearchData.encode (PellSearchData.step x))
  (H*(1+(PellSearchData.encode x).length)^4) (H*(1+(PellSearchData.encode x).length)^4) :=
 PaidPellSearchStep.raw_step

example (x : PellSearchData.State) :
 (PaidPellSearchStep.parsed x).left=x.second.bits ∧
 (PaidPellSearchStep.parsed x).right=x.threshold.bits := ⟨rfl,rfl⟩
example (x : PellSearchData.State) :
 (PaidPellSearchStep.compared x).left=[] ∧
 (PaidPellSearchStep.compared x).right=[] := ⟨rfl,rfl⟩

-- Actual comparison on little-endian data, including a retained leading zero.
example : ∃ ticks, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.program ticks
 ⟨some 0,(.eq,none,none),Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [true,false] [false,true]⟩ =
 some ⟨none,(.lt,none,none),Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] []⟩ := by
 obtain ⟨ticks,hr,_⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.complete [true,false] [false,true] (.eq,none,none)
 exact ⟨ticks,by simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.compareAux,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.update] using hr⟩

example : PellSearchData.step ⟨0,9,4,0⟩=⟨0,9,4,0⟩ := rfl
example : PellSearchData.step ⟨5,2,3,5⟩=⟨5,2,3,5⟩ := rfl
example : PellSearchData.step ⟨6,2,3,5⟩=⟨6,3,13,8⟩ := rfl

example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellSearchStep.program
 ⟨some .branch,PaidPellSearchStep.compareVar ⟨6,2,3,5⟩,
   PaidPellSearchStep.tape [] (PaidPellSearchStep.compared ⟨6,2,3,5⟩)⟩
 ⟨some .increment,default,PaidPellSearchStep.tape [] (PaidPellSearchStep.compared ⟨6,2,3,5⟩)⟩ 1 :=
 PaidPellSearchStep.branch_call ⟨6,2,3,5⟩
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellSearchStep.program
 ⟨some .branch,PaidPellSearchStep.compareVar ⟨5,2,3,5⟩,
   PaidPellSearchStep.tape [] (PaidPellSearchStep.compared ⟨5,2,3,5⟩)⟩
 ⟨some (.pair false default),default,PaidPellSearchStep.tape [] (PaidPellSearchStep.compared ⟨5,2,3,5⟩)⟩ 1 :=
 PaidPellSearchStep.branch_call ⟨5,2,3,5⟩

-- Continuing Pell arithmetic leaves its original a/b copies honestly present
-- in the source ledger; the final raw compiler actually clears these copies.
example (x : PellSearchData.State) (h:x.second<x.threshold) :
 PaidPellSearchStep.finalState x (.pell (.field false))=(natBits x.first).reverse := by
 simp [PaidPellSearchStep.finalState,PaidPellSearchStep.tape,PaidPellSearchStep.residual,h,
  PaidPellStep.field_preserved]
example (x : PellSearchData.State) (h:x.threshold≤x.second) :
 PaidPellSearchStep.finalState x (.pell (.field false))=[] := by
 have hn:¬x.second<x.threshold:=by omega
 simp [PaidPellSearchStep.finalState,PaidPellSearchStep.tape,PaidPellSearchStep.residual,hn]

example : Fintype PaidPellSearchStep.Slot := inferInstance
example : Fintype PaidPellSearchStep.Label := inferInstance
example : Fintype PaidPellSearchStep.Local := inferInstance

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogTwo
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (N : ℕ) (hN : 0<N) : Nat.clog 2 N=(N-1).bits.length :=
 PaidClogTwo.clog_eq_bits_length N hN
example (N : ℕ) (hN : 0<N) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidClogTwo.program
  (TM2.init PaidClogTwo.rawSlot (natBits N).reverse)
  ⟨none,default,PaidClogTwo.finalState N⟩ (10000*(1+(natBits N).length)^3) :=
 PaidClogTwo.source_exec N hN
example (N : ℕ) :
 PaidClogTwo.finalState N PaidClogTwo.outputSlot=(natBits (Nat.clog 2 N)).reverse :=
 PaidClogTwo.output N
example (N : ℕ) (hN : 0<N) :
 (natBits (Nat.clog 2 N)).length≤(natBits N).length := PaidClogTwo.output_length N hN

-- The source ledger retains original codec/markers; the raw compiler physically
-- erases them. The final raw machine has no supplied predecessor or width.
example :
 ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<c ∧
 ∀ N : ℕ,0<N → Runs M (natBits N) (natBits (Nat.clog 2 N))
  (c*(1+(natBits N).length)^6) (c*(1+(natBits N).length)^6) :=
 PaidClogTwo.raw_clog

example (N : ℕ) : PaidClogTwo.finalState N .junk=(natBits N).reverse := rfl
example (N : ℕ) : PaidClogTwo.finalState N .markers=List.replicate (Nat.clog 2 N) true := rfl

-- N=1: decrement retains a zero bit, normalization removes it, then the actual
-- empty-word length scan yields zero. NatEmit emits the one-bit zero field.
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.program 3
 ⟨some .borrow,default,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [true] []⟩ =
 some ⟨none,(true,none),Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [false] []⟩ := by
 simpa using Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.decrement_run 0 [] [] default
example : ∃ ticks last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.program ticks
 ⟨some 0,none,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack [false]⟩ =
 some ⟨none,last,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []⟩ := by
 obtain ⟨ticks,last,hr,_⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.complete [false] none
 exact ⟨ticks,last,hr⟩
example : ∃ ticks, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.program ticks
 ⟨some .count,none,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad [] [] [] []⟩ =
 some ⟨none,none,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad [] [] [] []⟩ := by
 obtain ⟨ticks,hr,_⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.LengthCounter.complete 0 [] [] none
 exact ⟨ticks,hr⟩
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.program 5
 ⟨some .count,none,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple [] [] []⟩ =
 some ⟨none,none,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple [] [] [false]⟩ := by
 simpa [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits] using (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatEmit.complete 0 [] none).1
example : PaidClogTwo.finalState 1 PaidClogTwo.outputSlot=[false] := rfl
example : Nat.clog 2 2=1 := rfl
example : Nat.clog 2 3=2 := rfl
example : Nat.clog 2 4=2 := rfl
example : Nat.clog 2 5=3 := rfl

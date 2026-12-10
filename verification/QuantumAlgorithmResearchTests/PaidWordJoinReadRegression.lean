import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoinRead
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoinRead

namespace QuantumAlgorithmResearchTests.PaidWordJoinReadRegression

noncomputable def outerAfter (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame outerCode saved (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple [true, false] [] [])

-- A zero outer field leaves a real, nonempty suffix and the unrelated left
-- bank intact. The zero encoding is the one false bit, not an empty input.
example {q : ℕ} (M : TM0.Machine Symbol (Fin (q + 1)))
    (v : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Local) (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits)
    (hreader : saved (.bank .reader) = natBits 0 ++ [true, false])
    (hmarkers : saved (.bank .markers) = [])
    (hpayload : saved (.bank .payload) = [])
    (hleft : saved (.bank .left) = [false, true]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.outer .unary), v, saved⟩
      ⟨some (.reset .counter), putOuter v (true, none), outerAfter saved⟩
      (50 * (1 + (natBits 0 ++ [true, false]).length + 0) ^ 2) ∧
    outerAfter saved (.bank .reader) = [true, false] ∧
    outerAfter saved (.bank .left) = [false, true] := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [outerAfter, hpayload, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField] using
      outer_execution M v saved 0 [true, false] hreader hmarkers
  · exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at outerCode saved _ outerCode_injective 0
  · rw [outerAfter, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside]
    · exact hleft
    · intro k; fin_cases k <;> simp [outerCode]

noncomputable def readAfter (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store [true, false] [] [] (3 : ℕ).bits []
      ((natBits 3).reverse ++ (natBits 2).reverse))

-- The second header must be prepended in stack order to the first one;
-- it leaves the payload suffix and an unrelated left bank unchanged.
example {q : ℕ} (M : TM0.Machine Symbol (Fin (q + 1)))
    (v : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Local) (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits)
    (hreader : saved (.bank .reader) = natBits 3 ++ [true, false])
    (hmarkers : saved (.bank .markers) = [])
    (hpayload : saved (.bank .payload) = [])
    (hcounter : saved (.bank .counter) = [])
    (htemp : saved (.bank .temp) = [])
    (hheader : saved (.bank .header) = (natBits 2).reverse)
    (hleft : saved (.bank .left) = [false, true]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.read true (.read .unary)), v, saved⟩
      ⟨some (.drain true 0), putRead v ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField (3 : ℕ).bits none), none),
        readAfter saved⟩
      (500 * (1 + (natBits 3 ++ [true, false]).length + ((natBits 2).reverse).length) ^ 2) ∧
    readAfter saved (.bank .reader) = [true, false] ∧
    readAfter saved (.bank .header) = (natBits 3).reverse ++ (natBits 2).reverse ∧
    readAfter saved (.bank .left) = [false, true] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [readAfter, hheader] using
      read_execution M true v saved 3 [true, false] hreader hmarkers hpayload hcounter htemp
  · exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved _ readCode_injective Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot.reader
  · exact Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved _ readCode_injective Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot.output
  · rw [readAfter, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside]
    · exact hleft
    · intro k; cases k <;> simp [QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode]

end QuantumAlgorithmResearchTests.PaidWordJoinReadRegression

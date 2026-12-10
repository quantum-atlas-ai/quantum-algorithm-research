import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeChronology
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Independent full parser contract and original-code execution consumers.
This covers the parser conjunct of G110, not the complete interactive controller.
-/
set_option autoImplicit false
namespace Tests.LCHSNativeChronologyRegression
open Turing
open QuantumAlgorithmResearch.LCHSCommutatorScaling


/-- Independently expanded expected type, not an alias for the model's Prop. -/
def ExpectedParser : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (ops : List NativeWord.Opcode),
    let input := NativeWord.encode n ops
    let output := NativeWord.encode n ops.reverse
    let B := 1 + input.length
    ∃ (ticks : ℕ) (v : NativeChronology.Parser.Local),
      0 < ticks ∧ ticks ≤ C * B ^ 3 ∧ v.accepted = true ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeChronology.Parser.program ticks
        (NativeChronology.Parser.initial input) = some (NativeChronology.Parser.final output v) ∧
      TM2.step NativeChronology.Parser.program (NativeChronology.Parser.final output v) = none ∧
      (∀ j < ticks, ∃ cfg : NativeChronology.Parser.Config,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeChronology.Parser.program j (NativeChronology.Parser.initial input) =
          some cfg ∧ cfg.l ≠ none) ∧
      (∀ extra, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeChronology.Parser.program (ticks + 1 + extra)
        (NativeChronology.Parser.initial input) = none) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock NativeChronology.Parser.program ticks
        (NativeChronology.Parser.initial input) ≤ C * B ^ 3 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock NativeChronology.Parser.program ticks
        (NativeChronology.Parser.initial input) ≤ C * B ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight NativeChronology.Parser.program ticks
        (NativeChronology.Parser.initial input) ≤ C * B ∧
      output.length = input.length ∧
      NativeWord.decode output = some (n, ops.reverse) ∧
      NativeChronology.Parser.dispatchedRecords n output = ops.reverse

theorem complete_contract : ExpectedParser := NativeChronology.Parser.parser_execution

def mixedRecords : List NativeWord.Opcode :=
  [.h 0, .cx 0 2, .rotation 0 3 4 5 false, .pauli 1 2 0,
    .phase 0 1 2 true, .forward, .mark, .backward]

/-- The two direction tags and mixed arities are consumed by a genuine run. -/
example : ∃ (ticks : ℕ) (v : NativeChronology.Parser.Local), 0 < ticks ∧ v.accepted = true ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeChronology.Parser.program ticks
      (NativeChronology.Parser.initial (NativeWord.encode 3 mixedRecords)) =
      some (NativeChronology.Parser.final (NativeWord.encode 3 mixedRecords.reverse) v) := by
  obtain ⟨C,hC,h⟩ := complete_contract
  obtain ⟨ticks,v,hpos,hbound,hv,hr,hrest⟩ := h 3 mixedRecords
  exact ⟨ticks,v,hpos,hv,hr⟩

/-- Header zero is read as a header; the following zero is the terminator. -/
example : ∃ (ticks : ℕ) (v : NativeChronology.Parser.Local), 0 < ticks ∧ v.accepted = true ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun NativeChronology.Parser.program ticks
      (NativeChronology.Parser.initial (NativeWord.encode 0 [])) =
      some (NativeChronology.Parser.final (NativeWord.encode 0 []) v) := by
  obtain ⟨C,hC,h⟩ := complete_contract
  obtain ⟨ticks,v,hpos,hbound,hv,hr,hrest⟩ := h 0 []
  exact ⟨ticks,v,hpos,hv,hr⟩

/-- Reversing records is observably different from reversing the byte stream. -/
example : NativeWord.encode 2 ([.h 1,.forward] : List NativeWord.Opcode).reverse ≠
    (NativeWord.encode 2 [.h 1,.forward]).reverse := by decide

end Tests.LCHSNativeChronologyRegression

#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeChronology.Parser.parser_execution
#print axioms Tests.LCHSNativeChronologyRegression.complete_contract

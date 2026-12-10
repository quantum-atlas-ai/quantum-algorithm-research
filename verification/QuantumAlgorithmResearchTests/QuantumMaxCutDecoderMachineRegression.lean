import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateDecoderMachine
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FiniteAlgorithmContract PaidFixedGateDecoderMachine

-- The unchanged original contract, with a single machine before every n and
-- every arbitrary payload. No parser/space/time certificate is a premise.
example : FiniteAlgorithmContract.DecoderPolynomialTime := decoderPolynomialTime

-- The proved raw degree is three for both actual TM0 time and space.
example : ∃ (q c : ℕ) (M : TM0.Machine (Option Bool) (Fin (q + 1))), 0 < c ∧
    ∀ (n : ℕ) (input : Bits), Runs M (decoderInput n input) (decoderOutput n input)
      (c * (n + input.length + 1) ^ 3) (c * (n + input.length + 1) ^ 3) := raw_machine

-- Exact raw-compiler ABI: literal initialization and only one final output
-- bank. Every auxiliary bank is physically empty on every rejection too.
example (n : ℕ) (input : Bits) : ∃ ticks last,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (TM2.init binaryKey (decoderInput n input).reverse) =
      some ⟨none, last, Function.update (fun _ => []) outputKey (decoderOutput n input).reverse⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init binaryKey (decoderInput n input).reverse) ≤
      1000000 * (1 + n + input.length) ^ 3 := by
  simpa only [init_eq] using complete_source n input default

-- Every typed nonempty/empty fixed-gate program preserves its whole original
-- canonical encoding, including the list header, after actual validation.
example {n : ℕ} (word : List (FixedGateExecution.LocalGate n)) : ∃ ticks last,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (TM2.init binaryKey (decoderInput n (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits word)).reverse) =
      some ⟨none, last, Function.update (fun _ => []) outputKey (true :: QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits word).reverse⟩ := by
  obtain ⟨ticks, last, hr, _⟩ := complete_source n (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits word) default
  have hd : decoderOutput n (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits word) = true :: QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits word := by
    simp [decoderOutput, decodeWord_wordBits]
  exact ⟨ticks, last, by simpa only [init_eq, hd] using hr⟩

-- Zero width and the canonical empty word produce true::the original word.
example : ∃ ticks last,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (TM2.init binaryKey (decoderInput 0 [false]).reverse) =
      some ⟨none, last, Function.update (fun _ => []) outputKey [false, true]⟩ := by
  obtain ⟨ticks, last, hr, _⟩ := complete_source 0 [false] default
  have hd : decoderOutput 0 [false] = [true, false] := by decide +kernel
  exact ⟨ticks, last, by simpa only [init_eq, hd, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] using hr⟩

-- A zero count with trailing data is rejected by the full composed machine.
example : ∃ ticks last,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (TM2.init binaryKey (decoderInput 3 [false, false]).reverse) =
      some ⟨none, last, Function.update (fun _ => []) outputKey [false]⟩ := by
  obtain ⟨ticks, last, hr, _⟩ := complete_source 3 [false, false] default
  have hd : decoderOutput 3 [false, false] = [false] := by decide +kernel
  exact ⟨ticks, last, by simpa only [init_eq, hd, List.reverse_singleton] using hr⟩

-- Actual header failure and actual equal-wire CNOT rejection, with all
-- working banks cleared, rather than a stand-alone Boolean specification.
example : ∃ ticks last,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (TM2.init binaryKey (decoderInput 0 [true, false, false]).reverse) =
      some ⟨none, last, Function.update (fun _ => []) outputKey [false]⟩ := by
  obtain ⟨ticks, last, hr, _⟩ := complete_source 0 [true, false, false] default
  have hd : decoderOutput 0 [true, false, false] = [false] := by decide +kernel
  exact ⟨ticks, last, by simpa only [init_eq, hd, List.reverse_singleton] using hr⟩

example : let input := natBits 1 ++ rawGateCodec.encode (7, 0, 0)
    ∃ ticks last,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (TM2.init binaryKey (decoderInput 2 input).reverse) =
        some ⟨none, last, Function.update (fun _ => []) outputKey [false]⟩ := by
  intro input
  obtain ⟨ticks, last, hr, _⟩ := complete_source 2 input default
  have hd : decoderOutput 2 input = [false] := by decide +kernel
  exact ⟨ticks, last, by simpa only [init_eq, hd, List.reverse_singleton] using hr⟩

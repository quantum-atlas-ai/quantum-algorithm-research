import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedGateRecordLoop
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution FiniteAlgorithmContract PaidFixedGateRecordLoop

-- Literal actual source runs: zero count accepts precisely an empty reader.
example (v : Local) :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 8 ⟨some (.guard (.counter .borrow)), v, ready [true] [] [] []⟩).map
      (fun last => last.var.ok) = some true := by rfl
example (v : Local) :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 8 ⟨some (.guard (.counter .borrow)), v, ready [true] [false] [] []⟩).map
      (fun last => last.var.ok) = some false := by rfl

-- A zero-extended counter is legal internal data. The guarded zero output
-- becomes all true; the loop obeys its flag and clears both counter/fuel.
example (v : Local) :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 15 ⟨some (.guard (.counter .borrow)), v,
      ready [true] [] [false, false] [true]⟩).map
        (fun last => (last.var.ok, last.stk (.inr 0), last.stk (.inr 2))) = some (true, [], []) := by rfl

-- Complete unchanged codec language and same-run fee; arbitrary little-endian
-- counters include malicious huge numeric values with short binary inputs.
example (n : ℕ) (input counter fuel : Bits) (v : Local) (hf : input.length ≤ fuel.length) :
    ∃ ticks last reader,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.guard (.counter .borrow)), v, ready n.bits.reverse input counter fuel⟩ =
          some ⟨none, last, ready n.bits.reverse reader [] []⟩ ∧
      last.ok = (FiniteAlgorithmContract.decodeWord n (natBits (binaryValue counter) ++ input)).isSome ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks
        ⟨some (.guard (.counter .borrow)), v, ready n.bits.reverse input counter fuel⟩ ≤
          20000 * (1 + n.bits.length + counter.length + fuel.length + input.length) ^ 3 :=
  complete n input counter fuel v hf

-- Actual accepted H record, with three canonical zero fields.
example (v : Local) : ∃ ticks last reader,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.guard (.counter .borrow)), v,
      ready (1 : ℕ).bits.reverse [false, false, false] [true] [false, false, false]⟩ =
        some ⟨none, last, ready (1 : ℕ).bits.reverse reader [] []⟩ ∧ last.ok = true := by
  obtain ⟨ticks, last, reader, hr, hok, _⟩ := complete 1 [false, false, false] [true]
    [false, false, false] v (by decide)
  have hd : (FiniteAlgorithmContract.decodeWord 1
      (natBits (binaryValue [true]) ++ [false, false, false])).isSome = true := by decide +kernel
  exact ⟨ticks, last, reader, hr, hok.trans hd⟩

-- Tag seven with equal control/target addresses is rejected by the real
-- borrowed record parser, not merely by a separately computed predicate.
example (v : Local) :
    let input := rawGateCodec.encode (7, 0, 0)
    ∃ ticks last reader,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.guard (.counter .borrow)), v,
        ready (2 : ℕ).bits.reverse input [true] input⟩ =
          some ⟨none, last, ready (2 : ℕ).bits.reverse reader [] []⟩ ∧ last.ok = false := by
  intro input
  obtain ⟨ticks, last, reader, hr, hok, _⟩ := complete 2 input [true] input v (le_refl _)
  have hd : (FiniteAlgorithmContract.decodeWord 2 (natBits (binaryValue [true]) ++ input)).isSome = false := by
    decide +kernel
  exact ⟨ticks, last, reader, hr, hok.trans hd⟩

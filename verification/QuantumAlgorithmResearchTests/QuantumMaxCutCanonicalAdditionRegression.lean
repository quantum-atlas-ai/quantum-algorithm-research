import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CanonicalGridMagnitudeAddition
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition

-- Literal original codec, including canonical zero and all length prefixes.
-- The same machine is fixed before arbitrary natural operands and returns
-- the exact canonical sum field on that same bounded physical run.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧ ∀ a b : ℕ,
    Runs M
      ((List.replicate a.bits.length true ++ [false] ++ a.bits) ++
        (List.replicate b.bits.length true ++ [false] ++ b.bits))
      (List.replicate (a + b).bits.length true ++ [false] ++ (a + b).bits)
      (c * (1 + (natBits a ++ natBits b).length) ^ 2)
      (c * (1 + (natBits a ++ natBits b).length) ^ 2) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.raw_adder

-- The complete source run clears every scratch bank and emits that same codec.
example (a b : ℕ) : ∃ steps,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program steps (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot.raw (natBits a ++ natBits b).reverse) =
      some ⟨none, default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.state [] [] [] [] [] [] [] [] (natBits (a + b)).reverse⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program steps
      (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot.raw (natBits a ++ natBits b).reverse) ≤
      10000 * (1 + (natBits a ++ natBits b).length) ^ 2 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.source_exec a b

-- Actual normalized grid numerator magnitudes, with no caller size premise.
-- This is a natural-magnitude sum, not a rational sum or table producer.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2),
    let z := PellGridTable.certifiedTable k i u v
    let B := PellGridDataSize.gridPolynomial (PellGateParameters.denominator k)
    Runs M (natBits z.1.num.natAbs ++ natBits z.2.num.natAbs)
      (natBits (z.1.num.natAbs + z.2.num.natAbs))
      (c * (4 * B + 7) ^ 2) (c * (4 * B + 7) ^ 2) :=
  CanonicalGridMagnitudeAddition.certified_numerators

example : natBits 0 = [false] := by decide +kernel
example : natBits (7 + 1) = [true, true, true, true, false, false, false, false, true] := by decide +kernel

-- Kernel execution crosses the original input parser, addition, canonicalizer,
-- length-prefixed emitter and all physical scratch drains.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program 36 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot.raw (natBits 0 ++ natBits 0).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .first, cfg.stk .second, cfg.stk .result, cfg.stk .temp, cfg.stk .output])) =
      some (none, [[], [], [], [], [], [], [], [], [false]]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program 36
    (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot.raw (natBits 0 ++ natBits 0).reverse) = 125 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program 107 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot.raw (natBits 7 ++ natBits 1).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .first, cfg.stk .second, cfg.stk .result, cfg.stk .temp, cfg.stk .output])) =
      some (none, [[], [], [], [], [], [], [], [],
        [true, false, false, false, false, true, true, true, true]]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program 107
    (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot.raw (natBits 7 ++ natBits 1).reverse) = 1438 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program 90 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot.raw (natBits 0 ++ natBits 5).reverse)).map
      (fun cfg => (cfg.l, cfg.stk .output)) = some (none, (natBits 5).reverse) := by decide +kernel

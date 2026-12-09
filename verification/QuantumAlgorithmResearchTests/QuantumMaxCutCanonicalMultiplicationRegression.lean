import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CanonicalGridMagnitudeMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatMultiplication
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication

-- Literal original codec, including canonical zero and all length prefixes.
-- The same machine is fixed before arbitrary natural operands and returns
-- the exact canonical product field on that same bounded physical run.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧ ∀ a b : ℕ,
    Runs M
      ((List.replicate a.bits.length true ++ [false] ++ a.bits) ++
        (List.replicate b.bits.length true ++ [false] ++ b.bits))
      (List.replicate (a * b).bits.length true ++ [false] ++ (a * b).bits)
      (c * (1 + (natBits a ++ natBits b).length) ^ 3)
      (c * (1 + (natBits a ++ natBits b).length) ^ 3) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.raw_multiplier

-- The complete source run clears every scratch bank and emits that same codec.
example (a b : ℕ) : ∃ steps,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program steps (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot.raw (natBits a ++ natBits b).reverse) =
      some ⟨none, default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.state [] [] [] [] [] [] [] [] (natBits (a * b)).reverse⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program steps
      (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot.raw (natBits a ++ natBits b).reverse) ≤
      20000 * (1 + (natBits a ++ natBits b).length) ^ 3 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.source_exec a b

-- Actual normalized grid numerator magnitudes, with no caller size premise.
-- This is a natural-magnitude product, not a rational product or table producer.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2),
    let z := PellGridTable.certifiedTable k i u v
    let B := PellGridDataSize.gridPolynomial (PellGateParameters.denominator k)
    Runs M (natBits z.1.num.natAbs ++ natBits z.2.num.natAbs)
      (natBits (z.1.num.natAbs * z.2.num.natAbs))
      (c * (4 * B + 7) ^ 3) (c * (4 * B + 7) ^ 3) :=
  CanonicalGridMagnitudeMultiplication.certified_numerators

-- The kernel executes both original-codec parsers, the complete multiplier,
-- zero trimming, original-codec emission and all scratch drains.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program 39 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot.raw (natBits 0 ++ natBits 0).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .first, cfg.stk .second, cfg.stk .result, cfg.stk .temp, cfg.stk .output])) =
      some (none, [[], [], [], [], [], [], [], [], [false]]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program 39
    (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot.raw (natBits 0 ++ natBits 0).reverse) = 130 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program 188 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot.raw (natBits 3 ++ natBits 6).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .first, cfg.stk .second, cfg.stk .result, cfg.stk .temp, cfg.stk .output])) =
      some (none, [[], [], [], [], [], [], [], [],
        [true, false, false, true, false, false, true, true, true, true, true]]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program 188
    (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot.raw (natBits 3 ++ natBits 6).reverse) = 2651 := by decide +kernel
-- The raw zero-times-five product has high zero padding. The whole codec
-- program actually removes it and emits the one-bit canonical zero field.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program 107 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot.raw (natBits 0 ++ natBits 5).reverse)).map
      (fun cfg => (cfg.l, cfg.stk .output)) = some (none, [false]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program 107
    (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot.raw (natBits 0 ++ natBits 5).reverse) = 952 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program 87 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot.raw (natBits 8 ++ natBits 0).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .first, cfg.stk .second, cfg.stk .result, cfg.stk .temp, cfg.stk .output])) =
      some (none, [[], [], [], [], [], [], [], [], [false]]) := by decide +kernel

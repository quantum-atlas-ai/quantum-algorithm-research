import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FramedGridMagnitudeAddition
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.FramedBinaryAddition
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidBinaryAddition
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition

-- One fixed physical machine reads two independently framed operand words.
-- No paired columns, argument-size bound, cost certificate or caller clock.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧ ∀ a b : Bits,
    ∃ result : Bits,
      Runs M ((Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame a.reverse ++ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame b.reverse).reverse) result
        (c * (a.length + b.length + 1) ^ 2) (c * (a.length + b.length + 1) ^ 2) ∧
      binaryValue result = binaryValue a + binaryValue b ∧
      result.length ≤ a.length + b.length + 1 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.raw_adder

-- Full same-run source consumer with all three scratch banks empty.
example (a b : Bits) : ∃ steps,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.program steps (TM2.init (0 : Fin 4) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input a b).reverse) =
      some ⟨none, default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.state [] [] [] (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryAddition.output a b).reverse⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.program steps (TM2.init (0 : Fin 4) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input a b).reverse) ≤
      100 * (a.length + b.length + 1) ^ 2 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.source_exec a b
example (a b : Bits) : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input a b).length = 2 * (a.length + b.length) + 2 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input_length a b

-- Real parser preserves the other bank and trailer, not just the sum value.
example (which : Bool) (xs rest dest other o : Bits) :
    ∃ steps,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.program steps
        ⟨some (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.parserLabel which), default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.parseState which (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame xs ++ rest) dest other o⟩ =
        some ⟨some (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.nextLabel which), default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.parseState which rest (xs.reverse ++ dest) other o⟩ ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.program steps
        ⟨some (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.parserLabel which), default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.parseState which (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame xs ++ rest) dest other o⟩ ≤
        20 * (xs.length + 1) * (xs.length + rest.length + dest.length + 1) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.parse_exec which xs rest dest other o

-- Kernel reduction traverses both parsers and every actual arithmetic step.
-- 7+1 propagates the carry over a physically exhausted second operand.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.program 10
      (TM2.init (0 : Fin 4) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input [true, true, true] [true]).reverse)).map
        (fun cfg : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.Config => (cfg.l, cfg.var, cfg.stk 0, cfg.stk 1, cfg.stk 2, cfg.stk 3)) =
      some (none, ((false, false, false, false) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.Local), [], [], [], [true, false, false, false]) := by rfl
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.program 10
    (TM2.init (0 : Fin 4) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input [true, true, true] [true]).reverse) = 224 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.program 3 (TM2.init (0 : Fin 4) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input [] []).reverse)).map
      (fun cfg => (cfg.l, cfg.stk 0, cfg.stk 1, cfg.stk 2, cfg.stk 3)) =
      some (none, [], [], [], []) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.program 3
    (TM2.init (0 : Fin 4) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input [] []).reverse) = 15 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.program 9
      (TM2.init (0 : Fin 4) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input [] [true, false, true]).reverse)).map
        (fun cfg => (cfg.l, cfg.stk 0, cfg.stk 1, cfg.stk 2, cfg.stk 3)) =
      some (none, [], [], [], [true, false, true]) := by decide +kernel

-- Actual normalized grid fields are tied to this same execution and budget.
-- Generation of the separately encoded input table is not part of this claim.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2),
    let z := PellGridTable.certifiedTable k i u v
    let B := PellGridDataSize.gridPolynomial (PellGateParameters.denominator k)
    ∃ result : Bits,
      Runs M ((Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame z.1.num.natAbs.bits.reverse ++ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame z.2.num.natAbs.bits.reverse).reverse) result
        (c * (2 * B + 3) ^ 2) (c * (2 * B + 3) ^ 2) ∧
      binaryValue result = z.1.num.natAbs + z.2.num.natAbs ∧ result.length ≤ 2 * B + 3 :=
  FramedGridMagnitudeAddition.certified_numerators
example : (2 ^ 11 : ℕ).bits.length = 12 := by decide +kernel
example : (0 : ℕ).bits.length = 0 := by decide +kernel

example (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2) :
    let z := PellGridTable.certifiedTable k i u v
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame z.1.num.natAbs.bits.reverse ++ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame z.2.num.natAbs.bits.reverse).reverse).length ≤
      4 * PellGridDataSize.gridPolynomial (PellGateParameters.denominator k) + 6 :=
  FramedGridMagnitudeAddition.certified_input_length k i u v

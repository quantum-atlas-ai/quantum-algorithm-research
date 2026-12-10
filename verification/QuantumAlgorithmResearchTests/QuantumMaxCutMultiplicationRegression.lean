import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GridMagnitudeMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.BinaryProductDefs
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.FramedBinaryAddition
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidBinaryAddition
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidBinaryMultiplication
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The actual repeated-addition loop has a nonincreasing linear span; a
-- sum-of-input-lengths adder bound would not suffice for this argument.
example (a b : Bits) : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryAddition.output a b).length ≤ max a.length b.length + 1 :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.BinaryProductDefs.add_length a b
example (a bs acc : Bits) (bit : Bool) :
    max ((if bit then Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryAddition.output acc a else acc).length)
        ((false :: a).length + bs.length) + bs.length + 1 ≤
      max acc.length (a.length + (bit :: bs).length) + (bit :: bs).length + 1 := by
  simpa only [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.BinaryProductDefs.span] using Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.BinaryProductDefs.step_span a bs acc bit

-- Same source run: real copy/add/restore/shift and all seven scratch drains.
example (a b : Bits) : ∃ (result : Bits) (ticks : ℕ),
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.program ticks
      ⟨some .loop, default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state a b [] [] [] [] [] []⟩ =
      some ⟨none, default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state [] [] [] [] [] [] [] result.reverse⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.program ticks
      ⟨some .loop, default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.state a b [] [] [] [] [] []⟩ ≤
      4000 * (a.length + b.length + 1) ^ 3 ∧
    binaryValue result = binaryValue a * binaryValue b ∧ result.length ≤ a.length + 2 * b.length :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidBinaryMultiplication.source_multiplier a b

-- One raw finite-control machine, not one machine per operand, includes
-- actual parsing and produces the exact product on that same charged run.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧ ∀ a b : Bits,
    ∃ result : Bits,
      Runs M ((Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame a.reverse ++ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.frame b.reverse).reverse) result
        (c * (a.length + b.length + 1) ^ 3) (c * (a.length + b.length + 1) ^ 3) ∧
      binaryValue result = binaryValue a * binaryValue b ∧ result.length ≤ a.length + 2 * b.length :=
  FramedBinaryMultiplication.raw_multiplier

-- Same actual grid magnitudes; input-field production and canonical output
-- are outside this raw product contract, and this is not a rational product.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2),
    let z := PellGridTable.certifiedTable k i u v
    let B := PellGridDataSize.gridPolynomial (PellGateParameters.denominator k)
    ∃ result : Bits,
      Runs M (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input z.1.num.natAbs.bits z.2.num.natAbs.bits) result
        (c * (2 * B + 3) ^ 3) (c * (2 * B + 3) ^ 3) ∧
      binaryValue result = z.1.num.natAbs * z.2.num.natAbs ∧ result.length ≤ 3 * B + 3 :=
  GridMagnitudeMultiplication.certified_numerators

example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.BinaryProductDefs.loop [true, true] [true, false, true] [] = [true, true, true, true] := by decide +kernel
example : binaryValue (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.BinaryProductDefs.loop [] [true, true, true] []) = 0 := by decide +kernel
example : binaryValue (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.BinaryProductDefs.loop [true, true, true] [true, true] []) = 21 := by decide +kernel

-- Full parser + multiplier execution. Observe every physical bank, not just
-- the pure model. A non-palindromic product also checks the final bit order.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun FramedBinaryMultiplication.program 7
      (TM2.init (none : FramedBinaryMultiplication.Slot) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input [] []).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk none, cfg.stk (some .left), cfg.stk (some .right), cfg.stk (some .acc),
        cfg.stk (some .temp), cfg.stk (some .copy), cfg.stk (some .arg), cfg.stk (some .sum), cfg.stk (some .output)])) =
      some (none, [[], [], [], [], [], [], [], [], []]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock FramedBinaryMultiplication.program 7
    (TM2.init (none : FramedBinaryMultiplication.Slot) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input [] []).reverse) = 21 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun FramedBinaryMultiplication.program 69
      (TM2.init (none : FramedBinaryMultiplication.Slot)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input [true, true] [true, false, true]).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk none, cfg.stk (some .left), cfg.stk (some .right), cfg.stk (some .acc),
        cfg.stk (some .temp), cfg.stk (some .copy), cfg.stk (some .arg), cfg.stk (some .sum), cfg.stk (some .output)])) =
      some (none, [[], [], [], [], [], [], [], [], [true, true, true, true]]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock FramedBinaryMultiplication.program 69
    (TM2.init (none : FramedBinaryMultiplication.Slot)
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input [true, true] [true, false, true]).reverse) = 839 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun FramedBinaryMultiplication.program 76
      (TM2.init (none : FramedBinaryMultiplication.Slot)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input [true, true] [false, true, true]).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk none, cfg.stk (some .left), cfg.stk (some .right), cfg.stk (some .acc),
        cfg.stk (some .temp), cfg.stk (some .copy), cfg.stk (some .arg), cfg.stk (some .sum), cfg.stk (some .output)])) =
      some (none, [[], [], [], [], [], [], [], [], [true, false, false, true, false]]) := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun FramedBinaryMultiplication.program 43
      (TM2.init (none : FramedBinaryMultiplication.Slot)
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input [] [true, false, true]).reverse)).map
      (fun cfg => (cfg.l, cfg.stk (some .output))) = some (none, [false, false]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock FramedBinaryMultiplication.program 76
    (TM2.init (none : FramedBinaryMultiplication.Slot)
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.FramedBinaryAddition.input [true, true] [false, true, true]).reverse) = 1001 := by decide +kernel

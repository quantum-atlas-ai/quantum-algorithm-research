import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairProductCoordinate
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidSumProducts
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts

-- One fixed machine before every arbitrary four-field input. No intermediate
-- product or externally assembled sum input is supplied by the consumer.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧ ∀ a b d e : ℕ,
    Runs M (natBits a ++ (natBits b ++ (natBits d ++ natBits e))) (natBits (a * b + d * e))
      (c * (1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input a b d e).length) ^ 3)
      (c * (1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input a b d e).length) ^ 3) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.raw_sum_products

example (a b c d : ℕ) : ∃ ticks,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.program ticks (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input a b c d).reverse) =
      some ⟨none, default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.state [] [] (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.operands [] [] [] []) [] [] [] [] [] (natBits (a * b + c * d)).reverse⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.program ticks (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input a b c d).reverse) ≤
      200000 * (1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input a b c d).length) ^ 3 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.source_exec a b c d

example (a b c d : ℕ) :
    (natBits (a * b) ++ natBits (c * d)).length ≤ 2 * (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input a b c d).length := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.intermediate_length a b c d
example (a b c d : ℕ) :
    (natBits (a * b + c * d)).length ≤ 2 * (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input a b c d).length + 1 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.output_length a b c d

-- A coordinate of actual redundant signed multiplication, with field order
-- specified by the input. Extraction/permutation and the second coordinate
-- are not being charged by this individual-coordinate statement.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
    ∀ (negative : Bool) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair),
    Runs M (PaidPairProductCoordinate.inputs negative x y)
      (natBits (if negative then x.1 * y.2 + x.2 * y.1 else x.1 * y.1 + x.2 * y.2))
      (c * (1 + (PaidPairProductCoordinate.inputs negative x y).length) ^ 3)
      (c * (1 + (PaidPairProductCoordinate.inputs negative x y).length) ^ 3) :=
  PaidPairProductCoordinate.raw_coordinate

example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2) (den den' negative : Bool),
    let z := RedundantGridTable.certifiedTable k i u v
    let x := PaidPairProductCoordinate.pairAt z r den
    let y := PaidPairProductCoordinate.pairAt z r' den'
    let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
    Runs M (PaidPairProductCoordinate.inputs negative x y)
      (natBits (PaidPairProductCoordinate.coordinate negative x y))
      (c * (8 * H + 13) ^ 3) (c * (8 * H + 13) ^ 3) := PaidPairProductCoordinate.grid_coordinate

-- Kernel executes the four original-field readers, two complete canonical
-- multipliers, physical intermediate join and canonical adder in one run.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.program 170 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input 0 0 0 0).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .first, cfg.stk .second, cfg.stk .third, cfg.stk .fourth, cfg.stk .temp,
        cfg.stk .pairA, cfg.stk .pairB, cfg.stk .product, cfg.stk .result, cfg.stk .joint, cfg.stk .output])) =
      some (none, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], (natBits (0 * 0 + 0 * 0)).reverse]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.program 170
    (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input 0 0 0 0).reverse) = 605 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.program 705 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input 3 6 2 5).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .first, cfg.stk .second, cfg.stk .third, cfg.stk .fourth, cfg.stk .temp,
        cfg.stk .pairA, cfg.stk .pairB, cfg.stk .product, cfg.stk .result, cfg.stk .joint, cfg.stk .output])) =
      some (none, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], (natBits (3 * 6 + 2 * 5)).reverse]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.program 705
    (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input 3 6 2 5).reverse) = 12542 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.program 290 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input 0 5 1 0).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .first, cfg.stk .second, cfg.stk .third, cfg.stk .fourth, cfg.stk .temp,
        cfg.stk .pairA, cfg.stk .pairB, cfg.stk .product, cfg.stk .result, cfg.stk .joint, cfg.stk .output])) =
      some (none, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], (natBits (0 * 5 + 1 * 0)).reverse]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.program 290
    (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input 0 5 1 0).reverse) = 2373 := by decide +kernel
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.program 337 (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input 1 1 1 1).reverse)).map
      (fun cfg => (cfg.l, [cfg.stk .raw, cfg.stk .reader, cfg.stk .markers, cfg.stk .payload,
        cfg.stk .first, cfg.stk .second, cfg.stk .third, cfg.stk .fourth, cfg.stk .temp,
        cfg.stk .pairA, cfg.stk .pairB, cfg.stk .product, cfg.stk .result, cfg.stk .joint, cfg.stk .output])) =
      some (none, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], (natBits (1 * 1 + 1 * 1)).reverse]) := by decide +kernel
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.program 337
    (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.Slot.raw (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidSumProducts.input 1 1 1 1).reverse) = 2748 := by decide +kernel

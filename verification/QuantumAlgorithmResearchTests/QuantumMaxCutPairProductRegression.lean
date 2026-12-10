import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantPairProduct
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication

-- Pin the finite local equality dictionary before placing it in the result tuple.
private instance localDecEq : DecidableEq Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.Local := inferInstance

-- The same fixed machine receives the two original signed pairs in order;
-- no pre-permuted arguments, intermediate products or second output are inputs.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧ ∀ a b d e : ℕ,
    Runs M (natBits a ++ (natBits b ++ (natBits d ++ natBits e)))
      (natBits (a * d + b * e) ++ natBits (a * e + b * d))
      (c * (1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b d e).length) ^ 3)
      (c * (1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b d e).length) ^ 3) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.raw_product

example (a b c d : ℕ) : ∃ ticks,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.program ticks (TM2.init (.work .raw) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b c d).reverse) =
      some ⟨none, default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.state (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.operands [] [] [] []) [] [] [] (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output a b c d).reverse⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.program ticks (TM2.init (.work .raw) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b c d).reverse) ≤
      1000000 * (1 + (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input a b c d).length) ^ 3 := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.source_exec a b c d

example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧ ∀ x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair,
    Runs M ((natBits x.1 ++ natBits x.2) ++ (natBits y.1 ++ natBits y.2))
      (natBits (x.1 * y.1 + x.2 * y.2) ++ natBits (x.1 * y.2 + x.2 * y.1))
      (c * (1 + (PaidRedundantPairProduct.encode x ++ PaidRedundantPairProduct.encode y).length) ^ 3)
      (c * (1 + (PaidRedundantPairProduct.encode x ++ PaidRedundantPairProduct.encode y).length) ^ 3) :=
  PaidRedundantPairProduct.raw_product

example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul x y) =
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value x * Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value_mul x y

example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2) (den den' : Bool),
    let z := RedundantGridTable.certifiedTable k i u v
    let x := PaidPairProductCoordinate.pairAt z r den
    let y := PaidPairProductCoordinate.pairAt z r' den'
    let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
    Runs M (PaidRedundantPairProduct.encode x ++ PaidRedundantPairProduct.encode y)
      (PaidRedundantPairProduct.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul x y))
      (c * (8 * H + 13) ^ 3) (c * (8 * H + 13) ^ 3) := PaidRedundantPairProduct.grid_product

-- Full kernel runs include eight physical codec emissions and both complete
-- arithmetic pipelines. The local recursion limit covers these literal traces.
set_option maxRecDepth 4096 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.program 445 (TM2.init (.work .raw) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input 0 0 0 0).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk (.arg 0), cfg.stk (.arg 1), cfg.stk (.arg 2), cfg.stk (.arg 3),
        cfg.stk (.work .raw), cfg.stk (.work .reader), cfg.stk (.work .markers), cfg.stk (.work .payload),
        cfg.stk (.work .first), cfg.stk (.work .second), cfg.stk (.work .third), cfg.stk (.work .fourth),
        cfg.stk (.work .temp), cfg.stk (.work .pairA), cfg.stk (.work .pairB), cfg.stk (.work .product),
        cfg.stk (.work .result), cfg.stk (.work .joint), cfg.stk (.work .output), cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output 0 0 0 0).reverse]) := by decide +kernel
set_option maxRecDepth 4096 in
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.program 445
    (TM2.init (.work .raw) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input 0 0 0 0).reverse) = 1641 := by decide +kernel
set_option maxRecDepth 4096 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.program 1689 (TM2.init (.work .raw) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input 3 6 2 5).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk (.arg 0), cfg.stk (.arg 1), cfg.stk (.arg 2), cfg.stk (.arg 3),
        cfg.stk (.work .raw), cfg.stk (.work .reader), cfg.stk (.work .markers), cfg.stk (.work .payload),
        cfg.stk (.work .first), cfg.stk (.work .second), cfg.stk (.work .third), cfg.stk (.work .fourth),
        cfg.stk (.work .temp), cfg.stk (.work .pairA), cfg.stk (.work .pairB), cfg.stk (.work .product),
        cfg.stk (.work .result), cfg.stk (.work .joint), cfg.stk (.work .output), cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output 3 6 2 5).reverse]) := by decide +kernel
set_option maxRecDepth 4096 in
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.program 1689
    (TM2.init (.work .raw) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input 3 6 2 5).reverse) = 31365 := by decide +kernel
set_option maxRecDepth 4096 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.program 995 (TM2.init (.work .raw) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input 1 1 2 1).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk (.arg 0), cfg.stk (.arg 1), cfg.stk (.arg 2), cfg.stk (.arg 3),
        cfg.stk (.work .raw), cfg.stk (.work .reader), cfg.stk (.work .markers), cfg.stk (.work .payload),
        cfg.stk (.work .first), cfg.stk (.work .second), cfg.stk (.work .third), cfg.stk (.work .fourth),
        cfg.stk (.work .temp), cfg.stk (.work .pairA), cfg.stk (.work .pairB), cfg.stk (.work .product),
        cfg.stk (.work .result), cfg.stk (.work .joint), cfg.stk (.work .output), cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output 1 1 2 1).reverse]) := by decide +kernel
set_option maxRecDepth 4096 in
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.program 995
    (TM2.init (.work .raw) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input 1 1 2 1).reverse) = 10277 := by decide +kernel
set_option maxRecDepth 4096 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.program 864 (TM2.init (.work .raw) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input 0 2 3 0).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk (.arg 0), cfg.stk (.arg 1), cfg.stk (.arg 2), cfg.stk (.arg 3),
        cfg.stk (.work .raw), cfg.stk (.work .reader), cfg.stk (.work .markers), cfg.stk (.work .payload),
        cfg.stk (.work .first), cfg.stk (.work .second), cfg.stk (.work .third), cfg.stk (.work .fourth),
        cfg.stk (.work .temp), cfg.stk (.work .pairA), cfg.stk (.work .pairB), cfg.stk (.work .product),
        cfg.stk (.work .result), cfg.stk (.work .joint), cfg.stk (.work .output), cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output 0 2 3 0).reverse]) := by decide +kernel
set_option maxRecDepth 4096 in
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.program 864
    (TM2.init (.work .raw) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.input 0 2 3 0).reverse) = 8540 := by decide +kernel

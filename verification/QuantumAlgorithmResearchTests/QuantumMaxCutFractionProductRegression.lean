import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionProduct
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidPairMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PaidFractionMultiplication
private instance localDecEq : DecidableEq Local := inferInstance

-- Fixed machine and coefficient before all eight arbitrary input naturals.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ a b c d e f g h : ℕ,
    Runs M (natBits a ++ (natBits b ++ (natBits c ++ (natBits d ++
      (natBits e ++ (natBits f ++ (natBits g ++ natBits h)))))))
      (natBits (a * e + b * f) ++ (natBits (a * f + b * e) ++
        (natBits (c * g + d * h) ++ natBits (c * h + d * g))))
      (coef * (1 + (input a b c d e f g h).length) ^ 3)
      (coef * (1 + (input a b c d e f g h).length) ^ 3) := by
  simpa only [input, output, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidPairMultiplication.output, List.append_assoc] using raw_product

example (a b c d e f g h : ℕ) : ∃ ticks,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks (TM2.init (.work (.work .raw)) (input a b c d e f g h).reverse) =
      some ⟨none, default, state (operands [] [] [] [] [] [] [] []) [] [] [] (output a b c d e f g h).reverse⟩ ∧
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init (.work (.work .raw)) (input a b c d e f g h).reverse) ≤
      5000000 * (1 + (input a b c d e f g h).length) ^ 3 := source_exec a b c d e f g h

-- Exact existing four-field codec and original Frac.mul, not merely a value
-- compatible with the rational product. No routed fields or intermediate data.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
    Runs M (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
      (natBits (x.num.1 * y.num.1 + x.num.2 * y.num.2) ++
        (natBits (x.num.1 * y.num.2 + x.num.2 * y.num.1) ++
          (natBits (x.den.1 * y.den.1 + x.den.2 * y.den.2) ++ natBits (x.den.1 * y.den.2 + x.den.2 * y.den.1))))
      (coef * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3)
      (coef * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3) := by
  obtain ⟨q, coef, M, hc, hM⟩ := PaidRedundantFractionProduct.raw_product
  refine ⟨q, coef, M, hc, ?_⟩
  intro x y
  simpa only [RedundantGridTable.encode, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul, List.append_assoc]
    using hM x y

example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x y) =
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x * Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul x y

example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2),
    let z := RedundantGridTable.certifiedTable k i u v
    let x := PaidRedundantFractionProduct.fracAt z r
    let y := PaidRedundantFractionProduct.fracAt z r'
    let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
    Runs M (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x y))
      (coef * (16 * H + 25) ^ 3) (coef * (16 * H + 25) ^ 3) := PaidRedundantFractionProduct.grid_product

private def negativeDenominator : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(3, 6), (0, 2), by decide⟩
private def negativeUnit : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(2, 5), (3, 0), by decide⟩
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul negativeDenominator negativeUnit) = (-3 / 2 : ℚ) := by decide +kernel

-- Literal complete kernel runs, with all 29 banks and the finite local state.
set_option maxRecDepth 8192 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1265 (TM2.init (.work (.work .raw)) (input 0 0 1 0 0 0 1 0).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk (.arg 0), cfg.stk (.arg 1), cfg.stk (.arg 2), cfg.stk (.arg 3),
        cfg.stk (.arg 4), cfg.stk (.arg 5), cfg.stk (.arg 6), cfg.stk (.arg 7),
        cfg.stk (.work (.arg 0)), cfg.stk (.work (.arg 1)), cfg.stk (.work (.arg 2)), cfg.stk (.work (.arg 3)),
        cfg.stk (.work (.work .raw)), cfg.stk (.work (.work .reader)), cfg.stk (.work (.work .markers)), cfg.stk (.work (.work .payload)),
        cfg.stk (.work (.work .first)), cfg.stk (.work (.work .second)), cfg.stk (.work (.work .third)), cfg.stk (.work (.work .fourth)),
        cfg.stk (.work (.work .temp)), cfg.stk (.work (.work .pairA)), cfg.stk (.work (.work .pairB)), cfg.stk (.work (.work .product)),
        cfg.stk (.work (.work .result)), cfg.stk (.work (.work .joint)), cfg.stk (.work (.work .output)), cfg.stk (.work .output),
        cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], (output 0 0 1 0 0 0 1 0).reverse]) := by decide +kernel
set_option maxRecDepth 8192 in
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1265
    (TM2.init (.work (.work .raw)) (input 0 0 1 0 0 0 1 0).reverse) = 7115 := by decide +kernel
set_option maxRecDepth 8192 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 2994 (TM2.init (.work (.work .raw)) (input 3 6 0 2 2 5 3 0).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk (.arg 0), cfg.stk (.arg 1), cfg.stk (.arg 2), cfg.stk (.arg 3),
        cfg.stk (.arg 4), cfg.stk (.arg 5), cfg.stk (.arg 6), cfg.stk (.arg 7),
        cfg.stk (.work (.arg 0)), cfg.stk (.work (.arg 1)), cfg.stk (.work (.arg 2)), cfg.stk (.work (.arg 3)),
        cfg.stk (.work (.work .raw)), cfg.stk (.work (.work .reader)), cfg.stk (.work (.work .markers)), cfg.stk (.work (.work .payload)),
        cfg.stk (.work (.work .first)), cfg.stk (.work (.work .second)), cfg.stk (.work (.work .third)), cfg.stk (.work (.work .fourth)),
        cfg.stk (.work (.work .temp)), cfg.stk (.work (.work .pairA)), cfg.stk (.work (.work .pairB)), cfg.stk (.work (.work .product)),
        cfg.stk (.work (.work .result)), cfg.stk (.work (.work .joint)), cfg.stk (.work (.work .output)), cfg.stk (.work .output),
        cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], (output 3 6 0 2 2 5 3 0).reverse]) := by decide +kernel
set_option maxRecDepth 8192 in
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 2994
    (TM2.init (.work (.work .raw)) (input 3 6 0 2 2 5 3 0).reverse) = 52730 := by decide +kernel
set_option maxRecDepth 8192 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 2151 (TM2.init (.work (.work .raw)) (input 1 1 2 1 2 1 1 0).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk (.arg 0), cfg.stk (.arg 1), cfg.stk (.arg 2), cfg.stk (.arg 3),
        cfg.stk (.arg 4), cfg.stk (.arg 5), cfg.stk (.arg 6), cfg.stk (.arg 7),
        cfg.stk (.work (.arg 0)), cfg.stk (.work (.arg 1)), cfg.stk (.work (.arg 2)), cfg.stk (.work (.arg 3)),
        cfg.stk (.work (.work .raw)), cfg.stk (.work (.work .reader)), cfg.stk (.work (.work .markers)), cfg.stk (.work (.work .payload)),
        cfg.stk (.work (.work .first)), cfg.stk (.work (.work .second)), cfg.stk (.work (.work .third)), cfg.stk (.work (.work .fourth)),
        cfg.stk (.work (.work .temp)), cfg.stk (.work (.work .pairA)), cfg.stk (.work (.work .pairB)), cfg.stk (.work (.work .product)),
        cfg.stk (.work (.work .result)), cfg.stk (.work (.work .joint)), cfg.stk (.work (.work .output)), cfg.stk (.work .output),
        cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], (output 1 1 2 1 2 1 1 0).reverse]) := by decide +kernel
set_option maxRecDepth 8192 in
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 2151
    (TM2.init (.work (.work .raw)) (input 1 1 2 1 2 1 1 0).reverse) = 23881 := by decide +kernel
set_option maxRecDepth 8192 in
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 1877 (TM2.init (.work (.work .raw)) (input 1 0 2 0 2 0 3 0).reverse)).map
      (fun cfg => (cfg.l, cfg.var, [cfg.stk (.arg 0), cfg.stk (.arg 1), cfg.stk (.arg 2), cfg.stk (.arg 3),
        cfg.stk (.arg 4), cfg.stk (.arg 5), cfg.stk (.arg 6), cfg.stk (.arg 7),
        cfg.stk (.work (.arg 0)), cfg.stk (.work (.arg 1)), cfg.stk (.work (.arg 2)), cfg.stk (.work (.arg 3)),
        cfg.stk (.work (.work .raw)), cfg.stk (.work (.work .reader)), cfg.stk (.work (.work .markers)), cfg.stk (.work (.work .payload)),
        cfg.stk (.work (.work .first)), cfg.stk (.work (.work .second)), cfg.stk (.work (.work .third)), cfg.stk (.work (.work .fourth)),
        cfg.stk (.work (.work .temp)), cfg.stk (.work (.work .pairA)), cfg.stk (.work (.work .pairB)), cfg.stk (.work (.work .product)),
        cfg.stk (.work (.work .result)), cfg.stk (.work (.work .joint)), cfg.stk (.work (.work .output)), cfg.stk (.work .output),
        cfg.stk .output])) =
      some (none, default, [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], (output 1 0 2 0 2 0 3 0).reverse]) := by decide +kernel
set_option maxRecDepth 8192 in
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program 1877
    (TM2.init (.work (.work .raw)) (input 1 0 2 0 2 0 3 0).reverse) = 18763 := by decide +kernel

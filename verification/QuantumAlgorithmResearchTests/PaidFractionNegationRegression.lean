import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionNegation
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionNegation.program
      ⟨some (.copy .emit), default,
        PaidFractionNegation.state (RedundantGridTable.encode x).reverse [] [] [] [] []⟩
      ⟨none, default,
        PaidFractionNegation.state (RedundantGridTable.encode x).reverse [] [] [] []
          (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg x)).reverse⟩
      (10000 * (1 + (RedundantGridTable.encode x).length) ^ 2) :=
  PaidFractionNegation.source_exec x

example {b : ℕ} {x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionNegation.program (PaidFractionNegation.initial x)
      ⟨none, default, PaidFractionNegation.finalState x⟩
      (10000 * (8 * b + 13) ^ 2) :=
  (PaidFractionNegation.source_exec x).mono (PaidFractionNegation.budget_bound hx)

-- Unequal numerator fields, zero fields, and a negative denominator are routed
-- in the same source execution; there is no denominator sign assumption.
example :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionNegation.program
      ⟨some (.copy .emit), default,
        PaidFractionNegation.state (PaidFractionNegation.input 0 1 0 3).reverse [] [] [] [] []⟩
      ⟨none, default,
        PaidFractionNegation.state (PaidFractionNegation.input 0 1 0 3).reverse [] [] [] []
          (PaidFractionNegation.input 1 0 0 3).reverse⟩
      (10000 * (1 + (PaidFractionNegation.input 0 1 0 3).length) ^ 2) :=
  PaidFractionNegation.fields_exec 0 1 0 3

-- Redundant zero stays redundant: negation swaps fields, without a free gcd
-- or normalization step.
example :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionNegation.program
      ⟨some (.copy .emit), default,
        PaidFractionNegation.state (PaidFractionNegation.input 2 2 1 0).reverse [] [] [] [] []⟩
      ⟨none, default,
        PaidFractionNegation.state (PaidFractionNegation.input 2 2 1 0).reverse [] [] [] []
          (PaidFractionNegation.input 2 2 1 0).reverse⟩
      (10000 * (1 + (PaidFractionNegation.input 2 2 1 0).length) ^ 2) :=
  PaidFractionNegation.fields_exec 2 2 1 0

example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidFractionNegation.program 9
      ⟨some (.copy .emit), default,
        PaidFractionNegation.state [false, false, true] [] [] [] [] []⟩).map
      (fun c => (c.l, c.stk .source, c.stk .reader, c.stk .temp, c.stk .output)) =
      some (some (.read 0 (.read .unary)), [false, false, true], [true, false, false], [], []) := rfl

example :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidFractionNegation.program 9
      ⟨some (.copy .emit), default,
        PaidFractionNegation.state [false, false, true] [] [] [] [] []⟩ = 88 := rfl

example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidFractionNegation.program 8
      ⟨some (.join1 0), default,
        PaidFractionNegation.state [true, false] [false, true, true] []
          [false, false, true] [] [true, true, false, true]⟩).map
      (fun c => (c.l, c.stk .source, c.stk .reader, c.stk .first, c.stk .temp, c.stk .output)) =
      some (some (.read 2 (.read .unary)), [true, false], [false, true, true], [], [],
        [false, false, true, true, true, false, true]) := rfl

example :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidFractionNegation.program 8
      ⟨some (.join1 0), default,
        PaidFractionNegation.state [true, false] [false, true, true] []
          [false, false, true] [] [true, true, false, true]⟩ = 96 := rfl

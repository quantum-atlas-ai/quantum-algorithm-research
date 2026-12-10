import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquare
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionSquare.program
      ⟨some (.copy false .emit), default,
        PaidFractionSquare.state (RedundantGridTable.encode x).reverse [] []
          (PaidFractionSquare.childInput [])⟩
      ⟨none, default,
        PaidFractionSquare.state (RedundantGridTable.encode x).reverse [] []
          (Function.update (fun _ => []) .output
            (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)).reverse)⟩
      (PaidFractionSquare.prepareBudget (RedundantGridTable.encode x).reverse + 1 +
        5000000 * (1 + 2 * (RedundantGridTable.encode x).length) ^ 3 + 1) :=
  PaidFractionSquare.source_exec x

example (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionSquare.program
      ⟨some (.copy false .emit), default,
        PaidFractionSquare.state bits [] [] (PaidFractionSquare.childInput [])⟩
      ⟨some .reset, default,
        PaidFractionSquare.state bits [] [] (PaidFractionSquare.childInput (bits ++ bits))⟩
      (PaidFractionSquare.prepareBudget bits) :=
  PaidFractionSquare.prepare_exec bits

example (bits : Bits) :
    PaidFractionSquare.prepareBudget bits =
      20 * bits.length ^ 2 + 34 * bits.length + 17 :=
  PaidFractionSquare.prepareBudget_closed_form bits

example {b : ℕ} {x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionSquare.program
      ⟨some (.copy false .emit), default,
        PaidFractionSquare.state (RedundantGridTable.encode x).reverse [] []
          (PaidFractionSquare.childInput [])⟩
      ⟨none, default,
        PaidFractionSquare.state (RedundantGridTable.encode x).reverse [] []
          (Function.update (fun _ => []) .output
            (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)).reverse)⟩
      (5100000 * (16 * b + 25) ^ 3) :=
  (PaidFractionSquare.source_exec x).mono (PaidFractionSquare.budget_bound hx)

example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidFractionSquare.program 25
      ⟨some (.copy false .emit), default,
        PaidFractionSquare.state [true, false, false] [] []
          (PaidFractionSquare.childInput [])⟩).map
      (fun c => (c.l, c.var, c.stk (.inr 0), c.stk (.inr 1), c.stk (.inr 2),
        c.stk (.inl PaidFractionSquare.rawSlot), c.stk (.inl .output))) =
      some (some .reset, default, [true, false, false], [], [],
        [true, false, false, true, false, false], []) := rfl

example :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidFractionSquare.program 25
      ⟨some (.copy false .emit), default,
        PaidFractionSquare.state [true, false, false] [] []
          (PaidFractionSquare.childInput [])⟩ = 299 := rfl

example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidFractionSquare.program 7
      ⟨some (.copy false .emit), default,
        PaidFractionSquare.state [] [] [] (PaidFractionSquare.childInput [])⟩).map
      (fun c => (c.l, c.var, c.stk (.inr 0), c.stk (.inr 1), c.stk (.inr 2),
        c.stk (.inl PaidFractionSquare.rawSlot))) =
      some (some .reset, default, [], [], [], []) := rfl

example :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidFractionSquare.program 7
      ⟨some (.copy false .emit), default,
        PaidFractionSquare.state [] [] [] (PaidFractionSquare.childInput [])⟩ = 17 := rfl

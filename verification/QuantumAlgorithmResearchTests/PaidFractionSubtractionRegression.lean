import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSubtraction
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    ∃ last : PaidFractionSubtraction.Config,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionSubtraction.program
        (PaidFractionSubtraction.initial x y) last
        (PaidFractionNegation.budget y +
          PaidFractionSubtraction.copyBudget (RedundantGridTable.encode x).reverse +
          PaidFractionSubtraction.transferBudget (RedundantGridTable.encode x).reverse +
          PaidFractionMultiplicationAdditionHandoff.handoffBudget
            (RedundantGridTable.encode x).reverse
            (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y)).reverse +
          PaidFractionAdditionFullPipeline.budgetOfFractions x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg y) + 1) ∧
      last.l = none ∧ last.var = default ∧
      last.stk (.addition (.emit .output)) =
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub x y)).reverse ∧
      last.stk .source = (RedundantGridTable.encode x).reverse ∧
      last.stk (.negation .source) = (RedundantGridTable.encode y).reverse ∧
      last.stk .first = [] ∧ last.stk (.negation .output) = [] ∧
      last.stk (.temp false) = [] ∧ last.stk (.temp true) = [] ∧
      last.stk .restore = [] ∧ last.stk .staging = [] := by
  refine ⟨⟨none, default, PaidFractionSubtraction.finalState x y⟩,
    PaidFractionSubtraction.source_exec x y, rfl, rfl,
    PaidFractionSubtraction.output x y, PaidFractionSubtraction.sourceX x y,
    PaidFractionSubtraction.sourceY x y, rfl, ?_, rfl, rfl, rfl, rfl⟩
  simp [PaidFractionSubtraction.finalState, PaidFractionSubtraction.state,
    PaidFractionSubtraction.negationCleared]

example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidFractionSubtraction.program 13
      ⟨some (.copy .emit), default,
        PaidFractionSubtraction.state [true, false, false] [] [] []
          (fun _ => []) (fun _ => []) (fun _ => [])⟩).map
      (fun c => (c.l, c.var, c.stk .source, c.stk .restore,
        c.stk .staging, c.stk .first)) =
      some (some (.handoff default), default, [true, false, false], [], [],
        [true, false, false]) := rfl

example :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidFractionSubtraction.program 13
      ⟨some (.copy .emit), default,
        PaidFractionSubtraction.state [true, false, false] [] [] []
          (fun _ => []) (fun _ => []) (fun _ => [])⟩ = 124 := rfl

example : PaidFractionSubtraction.handoffCode .second = .negation .output := rfl
example : PaidFractionSubtraction.handoffCode .input = .addition PaidFractionSubtraction.rawKey := rfl

example {b c : ℕ} {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) :
    PaidFractionSubtraction.budget x y ≤
      10135 * (8 * b + 8 * c + 25) ^ 2 +
        524000000 * (8 * b + 8 * c + 25) ^ 3 + 11 :=
  PaidFractionSubtraction.budget_bound hx hy

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAdditionFromCodecs
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example : Fintype PaidFractionAdditionFromCodecs.Local := inferInstance

example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    ∃ last : PaidFractionAdditionFromCodecs.Config,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionFromCodecs.program
        ⟨some (.handoff default), default,
          PaidFractionAdditionFromCodecs.state (RedundantGridTable.encode x).reverse
            (RedundantGridTable.encode y).reverse [] [] (fun _ => [])⟩ last
        (PaidFractionMultiplicationAdditionHandoff.handoffBudget
          (RedundantGridTable.encode x).reverse (RedundantGridTable.encode y).reverse +
          PaidFractionAdditionFullPipeline.budgetOfFractions x y + 1) ∧
      last.l = none ∧
      last.stk PaidFractionAdditionFromCodecs.outputSlot =
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y)).reverse ∧
      last.stk .first = [] ∧ last.stk .second = [] ∧
      last.stk (.temp false) = [] ∧ last.stk (.temp true) = [] ∧
      (∀ k, last.stk (.addition k) =
        PaidFractionAdditionFullPipeline.outputOfFractions x y k) := by
  exact ⟨⟨none, default, PaidFractionAdditionFromCodecs.finalState x y⟩,
    PaidFractionAdditionFromCodecs.source_exec x y, rfl,
    PaidFractionAdditionFromCodecs.output x y, rfl, rfl, rfl, rfl, fun _ => rfl⟩

example {b c : ℕ} {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b x) (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c y) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFractionAdditionFromCodecs.program
      (PaidFractionAdditionFromCodecs.initial x y)
      ⟨none, default, PaidFractionAdditionFromCodecs.finalState x y⟩
      (100 * (8 * b + 8 * c + 25) ^ 2 +
        524000000 * (8 * b + 8 * c + 25) ^ 3 + 11) :=
  (PaidFractionAdditionFromCodecs.source_exec x y).mono
    (PaidFractionAdditionFromCodecs.budget_bound hx hy)

example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidFractionAdditionFromCodecs.program 15
      ⟨some (.handoff default), default,
        PaidFractionAdditionFromCodecs.state [true, false] [false, true, true]
          [] [] (fun _ => [])⟩).map
      (fun c => (c.l, c.stk .first, c.stk .second, c.stk (.temp false),
        c.stk (.temp true), c.stk (.addition PaidFractionAdditionFromCodecs.rawKey))) =
      some (some (.addition default), [], [], [], [], [false, true, true, true, false]) := rfl

example :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock PaidFractionAdditionFromCodecs.program 15
      ⟨some (.handoff default), default,
        PaidFractionAdditionFromCodecs.state [true, false] [false, true, true]
          [] [] (fun _ => [])⟩ = 127 := rfl

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellIncumbentStep
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example {α : Type} (score : α → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (encode : α → Bits)
    (incumbent candidate : α) (active : Bool) (banks : Bool → Bits)
    (hi : banks active = encode incumbent) (hc : banks (!active) = encode candidate) :
    ∃ last : PaidPellIncumbentStep.Config,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellIncumbentStep.program
        (PaidPellIncumbentStep.initial (score candidate) (score incumbent) active banks) last
        (PaidFractionAdditionSignPipeline.combinedBudget
          (score candidate) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (score incumbent)) + 4) ∧
      last.l = none ∧
      last.stk (.inr last.var.2.1) =
        encode (RedundantOrder.scanStep score incumbent candidate) ∧
      last.stk PaidPellIncumbentStep.flagKey = [] ∧
      (∀ bank, last.stk (.inr bank) = banks bank) :=
  PaidPellIncumbentStep.source_exec_selects score encode incumbent candidate active banks hi hc

example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (active : Bool)
    (h : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value y) :
    PaidPellIncumbentStep.chooseBank active (PaidPellIncumbentStep.improves x y) = active :=
  PaidPellIncumbentStep.tie_keeps_bank x y active h

example {b : ℕ} (k : ℕ) (A : RedundantPellSelection.Qubit)
    (hA : RedundantPellSelection.MatrixBound b A)
    (incumbent candidate : PellRationalSelection.Index k)
    (active : Bool) (banks : Bool → Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellIncumbentStep.program
      (PaidPellIncumbentStep.initial (RedundantPellSelection.scores k A candidate)
        (RedundantPellSelection.scores k A incumbent) active banks)
      ⟨none,
        (default, PaidPellIncumbentStep.chooseBank active
          (PaidPellIncumbentStep.improves (RedundantPellSelection.scores k A candidate)
            (RedundantPellSelection.scores k A incumbent)), none),
        PaidPellIncumbentStep.finalState (RedundantPellSelection.scores k A candidate)
          (RedundantPellSelection.scores k A incumbent) banks⟩
      ((524000000 * (8 * RedundantPellSelection.scoreBudget b k +
          8 * RedundantPellSelection.scoreBudget b k + 25) ^ 3 + 10) +
        1000 * (8 * (2 * RedundantPellSelection.scoreBudget b k + 2) + 13) ^ 2 + 6) :=
  PaidPellIncumbentStep.candidate_source_exec k A hA incumbent candidate active banks

example :
    (TM2.step PaidPellIncumbentStep.program
      ⟨some .choose, (default, false, none),
        Function.update (fun _ => []) PaidPellIncumbentStep.flagKey [true]⟩).map
      (fun c => c.var.2.1) = some true := rfl

example :
    (TM2.step PaidPellIncumbentStep.program
      ⟨some .choose, (default, true, none),
        Function.update (fun _ => []) PaidPellIncumbentStep.flagKey [false]⟩).map
      (fun c => c.var.2.1) = some true := rfl

example :
    (TM2.step PaidPellIncumbentStep.program
      ⟨some .choose, (default, false, none),
        Function.update (fun _ => []) PaidPellIncumbentStep.flagKey [true]⟩).map
      (fun c => c.stk PaidPellIncumbentStep.flagKey) = some [] := rfl

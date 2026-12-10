import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanCycle
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidIncumbentBankRefresh
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (active : Bool) (banks : Bool → Bits) (incoming : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.program
      ⟨some .start, (active, none), Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.state banks incoming []⟩
      ⟨none, (active, none),
        Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.state (Function.update banks (!active) incoming) [] []⟩
      (20 * (1 + (banks (!active)).length + incoming.length) ^ 2) :=
  (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.source_exec active banks incoming).mono
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.budget_bound _ _)

example {α : Type} (score : α → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (encode : α → Bits)
    (incumbent candidate : α) (active : Bool) (banks : Bool → Bits) (incoming : Bits)
    (hi : banks active = encode incumbent) (hc : banks (!active) = encode candidate) :
    ∃ last : PaidPellScanCycle.Config,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellScanCycle.program
        (PaidPellScanCycle.initial (score candidate) (score incumbent) active banks incoming) last
        (PaidPellScanCycle.budget (score candidate) (score incumbent) active banks incoming) ∧
      last.l = none ∧
      last.stk (.inl (.inr last.var.1.2.1)) =
        encode (RedundantOrder.scanStep score incumbent candidate) ∧
      last.stk (.inl (.inr (!last.var.1.2.1))) = incoming ∧
      last.stk (.inr 0) = [] ∧ last.stk (.inr 1) = [] := by
  refine ⟨⟨none, PaidPellScanCycle.finalLocal (score candidate) (score incumbent) active,
      PaidPellScanCycle.finalState (score candidate) (score incumbent) active banks incoming⟩,
    PaidPellScanCycle.source_exec _ _ active banks incoming, rfl,
    PaidPellScanCycle.selected_bank score encode incumbent candidate active banks incoming hi hc,
    PaidPellScanCycle.next_candidate _ _ active banks incoming, rfl, rfl⟩

example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.program 13
      ⟨some .start, (true, none),
        Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.state
          (fun b => if b then [false] else [true, true]) [true, false, false] []⟩).map
      (fun c => (c.l, c.var, c.stk (.bank true), c.stk (.bank false),
        c.stk .incoming, c.stk .temp)) =
      some (none, (true, none), [false], [true, false, false], [], []) := rfl

example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.program 12
      ⟨some .start, (false, none),
        Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.state
          (fun b => if b then [false, false, false] else [true]) [true, false] []⟩).map
      (fun c => (c.l, c.var, c.stk (.bank true), c.stk (.bank false),
        c.stk .incoming, c.stk .temp)) =
      some (none, (false, none), [true, false], [true], [], []) := rfl

example :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.program 5
      ⟨some .start, (false, none), Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.state (fun _ => []) [] []⟩ = 11 := rfl

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinCountPreparation
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Only the original d field is supplied. Both d+3 tapes are real outputs,
-- with an explicit empty complement and no retained local register.
example (d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidMachinCountPreparation.program
      (TM2.init (.work .raw) (natBits d).reverse)
      ⟨none, default,
        Function.update (Function.update (fun _ => []) (.work .output) (natBits (d + 3)).reverse)
          .second (natBits (d + 3)).reverse⟩
      (PaidMachinCountPreparation.budget d) := PaidMachinCountPreparation.source_exec d

example (d : ℕ) : PaidMachinCountPreparation.budget d ≤
    400000 * (1 + (natBits d).length) ^ 2 := PaidMachinCountPreparation.budget_bound d

example : Fintype PaidMachinCountPreparation.Slot := inferInstance
example : Fintype PaidMachinCountPreparation.Label := inferInstance
example : Fintype PaidMachinCountPreparation.Local := inferInstance

-- One source transition appends the actual fixed three codec to the raw field.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidMachinCountPreparation.program 1
      (TM2.init (.work .raw) (natBits 4).reverse)).map
      (fun c => (c.l, c.stk (.work .raw), c.stk (.work .output), c.stk .second)) =
      some (some (.addition (.start 0)), (natBits 4 ++ natBits 3).reverse, [], []) := rfl

-- The preserving copy yields a forward payload, which is actually transferred
-- into a second reverse tape. Its first source remains untouched.
example :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun PaidMachinCountPreparation.program 4
      ⟨some (.transfer 0), default,
        PaidMachinCountPreparation.state [] [true, false, false] [false, false, true] []⟩).map
      (fun c => (c.l, c.stk (.work .output), c.stk .copied, c.stk .second)) =
      some (some .done, [true, false, false], [], [true, false, false]) := rfl

example :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidMachinCountPreparation.program
      (TM2.init (.work .raw) (natBits 0).reverse)
      ⟨none, default,
        Function.update (Function.update (fun _ => []) (.work .output) (natBits 3).reverse)
          .second (natBits 3).reverse⟩
      (PaidMachinCountPreparation.budget 0) := PaidMachinCountPreparation.source_exec 0

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- One machine updates every field of the supplied original State. The literal
-- next encoding includes both counters, the flipped sign, and the original add.
example (base : ℕ) (hb : 0 < base) :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ s : RedundantMachinRecurrence.State,
        Runs M (PaidMachinStateFrontend.input s.power s.odd s.negative s.acc)
          (PaidMachinStateFrontend.input (s.power * (base * base)) (s.odd + 2) (!s.negative)
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add s.acc
              (RedundantMachinRecurrence.termData s.negative s.power s.odd s.power_pos s.odd_pos)))
          (coef * PaidMachinStateResources.sizeBudget base
            (PaidMachinStateFrontend.input s.power s.odd s.negative s.acc).length)
          (coef * PaidMachinStateResources.sizeBudget base
            (PaidMachinStateFrontend.input s.power s.odd s.negative s.acc).length) :=
  PaidMachinStateResources.raw_step base hb

example (base : ℕ) (s : RedundantMachinRecurrence.State) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidMachinStateStep.program base)
      (TM2.init (.front .raw) (PaidMachinStateFrontend.input s.power s.odd s.negative s.acc).reverse)
      ⟨none, default, PaidMachinStateStep.finalState base s⟩
      (PaidMachinStateFrontend.budget s.power s.odd s.negative s.acc +
        PaidMachinAccumulate.budget s.power s.odd s.negative s.power_pos s.odd_pos s.acc +
        PaidMachinCounters.budget base s.power s.odd +
        PaidMachinStatePack.budget (s.power * (base * base)) (s.odd + 2) (!s.negative)
          (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add s.acc
            (RedundantMachinRecurrence.termData s.negative s.power s.odd s.power_pos s.odd_pos)) + 1) :=
  PaidMachinStateStep.source_exec base s

example : PaidMachinStateStep.accumulateCode PaidMachinAccumulate.termInputSlot =
    .front PaidMachinStateFrontend.termSlot := rfl
example : PaidMachinStateStep.packCode PaidMachinStatePack.countersSlot = .counters .output := rfl
example : PaidMachinStateStep.packCode PaidMachinStatePack.accumulatorSlot =
    .accumulate PaidMachinAccumulate.outputSlot := rfl
example : PaidMachinStateStep.packCode PaidMachinStatePack.signSlot =
    .front PaidMachinStateFrontend.signSlot := rfl

example : Fintype PaidMachinStateStep.Slot := inferInstance
example : Fintype PaidMachinStateStep.Label := inferInstance
example : Fintype PaidMachinStateStep.Local := inferInstance

-- After two complete steps every original field has advanced, with redundant
-- accumulator cancellation retained rather than normalized away.
example :
    (RedundantMachinRecurrence.run 5 (by decide) 2).power = 3125 ∧
    (RedundantMachinRecurrence.run 5 (by decide) 2).odd = 5 ∧
    (RedundantMachinRecurrence.run 5 (by decide) 2).negative = false ∧
    (RedundantMachinRecurrence.run 5 (by decide) 2).acc.num = (375, 5) ∧
    (RedundantMachinRecurrence.run 5 (by decide) 2).acc.den = (1875, 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

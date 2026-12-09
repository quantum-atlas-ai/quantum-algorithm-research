import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAccumulateRaw
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- A single original input, a single uniform TM0, and a literal input-only cost.
-- The machine premise does not ask the caller for an execution or clean state.
example :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ (power odd : ℕ) (negative : Bool) (hp : 0 < power) (ho : 0 < odd)
        (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
        let raw := framed ((natBits power ++ natBits odd) ++ [negative]) ++ RedundantGridTable.encode acc
        let d := 1000000000000 * (1 + raw.length) ^ 3
        let h := raw.length + d
        Runs M raw
          (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add acc
            (RedundantMachinRecurrence.termData negative power odd hp ho)))
          (coef * ((1 + raw.length) ^ 2 +
            (d + 40 * (1 + h) ^ 2 +
              Fintype.card PaidMachinAccumulateFrontend.Slot * (h ^ 2 + 3 * h + 3) + 2) +
            (1 + h) ^ 2))
          (coef * ((1 + raw.length) ^ 2 +
            (d + 40 * (1 + h) ^ 2 +
              Fintype.card PaidMachinAccumulateFrontend.Slot * (h ^ 2 + 3 * h + 3) + 2) +
            (1 + h) ^ 2)) := PaidMachinAccumulateRaw.raw_accumulate

-- The physical term output is the adder's actual second input stack.
example : PaidMachinAccumulate.additionCode .second = .term .output := rfl

example (power odd : ℕ) (negative : Bool) (hp : 0 < power) (ho : 0 < odd)
    (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidMachinAccumulateFrontend.program
      (TM2.init .raw (framed ((natBits power ++ natBits odd) ++ [negative]) ++
        RedundantGridTable.encode acc).reverse)
      ⟨none, default, PaidMachinAccumulateFrontend.finalState acc
        (RedundantMachinRecurrence.termData negative power odd hp ho)⟩
      (PaidMachinAccumulateFrontend.budget power odd negative hp ho acc) :=
  PaidMachinAccumulateFrontend.source_exec power odd negative hp ho acc

example :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ (v L : ℕ) (_hv : 0 < v),
        Runs M
          (framed ((natBits (v ^ (2 * L + 1)) ++ natBits (2 * L + 1)) ++
            [RedundantMachinRecurrence.parity L]) ++
            RedundantGridTable.encode (RedundantCayley.atan
              (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat v)) L))
          (RedundantGridTable.encode (RedundantCayley.atan
            (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat v)) (L + 1)))
          (coef * PaidMachinAccumulateRaw.sizeBudget (PaidMachinAccumulateRaw.originalInput v L).length)
          (coef * PaidMachinAccumulateRaw.sizeBudget (PaidMachinAccumulateRaw.originalInput v L).length) :=
  PaidMachinAccumulateRaw.raw_original_step

example : Fintype PaidMachinAccumulate.Slot := inferInstance
example : Fintype PaidMachinAccumulate.Local := inferInstance
example : Fintype PaidMachinAccumulateFrontend.Label := inferInstance
example : Fintype PaidMachinAccumulateFrontend.Local := inferInstance

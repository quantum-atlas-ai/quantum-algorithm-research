import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinPiResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The execution begins at the original single precision field. The abstract
-- branch contracts here are discharged by actual branch machines in raw_pi.
example {q5 q239 : ℕ}
    (M5 : TM0.Machine Symbol (Fin (q5 + 1))) (M239 : TM0.Machine Symbol (Fin (q239 + 1))) (D : ℕ)
    (h5 : ∀ n, Runs M5 (natBits n)
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 16)
        (RedundantCayley.atan (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 5)) n)))
      (PaidMachinPiSource.time5 D n) (PaidMachinPiSource.time5 D n))
    (h239 : ∀ n, Runs M239 (natBits n)
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 4)
        (RedundantCayley.atan (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 239)) n)))
      (PaidMachinPiSource.time239 D n) (PaidMachinPiSource.time239 D n))
    (d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidMachinPiSource.program M5 M239)
      (TM2.init (.front PaidMachinCountPreparation.rawSlot) (natBits d).reverse)
      ⟨none, default, PaidMachinPiSource.finalState d⟩
      (PaidMachinCountPreparation.budget d +
        Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (d + 3)).length (PaidMachinPiSource.time5 D (d + 3)) +
        Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (d + 3)).length (PaidMachinPiSource.time239 D (d + 3)) +
        PaidFractionSubtraction.budget (PaidMachinPiSource.left d) (PaidMachinPiSource.right d) + 1) :=
  PaidMachinPiSource.source_exec M5 M239 D h5 h239 d

example (d : ℕ) : PaidMachinPiSource.finalState d PaidMachinPiSource.outputSlot =
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 16)
        (RedundantCayley.atan (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 5)) (d + 3)))
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 4)
        (RedundantCayley.atan (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 239)) (d + 3))))).reverse :=
  PaidMachinPiSource.output d

example : PaidMachinPiSource.call5Code .raw = .front PaidMachinCountPreparation.firstSlot := rfl
example : PaidMachinPiSource.call239Code .raw = .front PaidMachinCountPreparation.secondSlot := rfl
example : PaidMachinPiSource.subCode PaidFractionSubtraction.sourceXSlot = .call5 .output := rfl
example : PaidMachinPiSource.subCode PaidFractionSubtraction.sourceYSlot = .call239 .output := rfl

example : Fintype PaidMachinPiSource.Slot := inferInstance
example : Fintype (PaidMachinPiSource.Label 0 1) := inferInstance
example : Fintype PaidMachinPiSource.Local := inferInstance

-- Precision zero calls three actual terms in each branch.
example : PaidMachinPiSource.left 0 = PaidMachinScaledAtan.scaled 5 16 3 := rfl
example : PaidMachinPiSource.right 0 = PaidMachinScaledAtan.scaled 239 4 3 := rfl

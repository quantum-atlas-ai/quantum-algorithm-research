import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInitSource
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- The fixed raw programs receive only the four original natural fields.
example {qA qP qV : ℕ} (A : TM0.Machine Symbol (Fin (qA + 1)))
    (P : TM0.Machine Symbol (Fin (qP + 1))) (V : TM0.Machine Symbol (Fin (qV + 1)))
    (D K H : ℕ)
    (hA : ∀ q r t d, Runs A (natBits q ++ natBits r ++ natBits t ++ natBits d)
      (RedundantGridTable.encode (CayleyInitData.angle q r t d))
      (PaidCayleyInitSource.angleTime D K H q r t d) (PaidCayleyInitSource.angleTime D K H q r t d))
    (hP : ∀ d, Runs P (natBits d) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat (2 * 2 ^ d)))
      (H * (d + 4) ^ 3) (H * (d + 4) ^ 3))
    (hV : ∀ x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac, Runs V (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div x y))
      (H * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3)
      (H * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3))
    (q r t d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidCayleyInitSource.program A P V)
      (TM2.init PaidCayleyInitSource.rawSlot
        (natBits q ++ natBits r ++ natBits t ++ natBits d).reverse)
      ⟨none, default, PaidCayleyInitSource.finalState q r t d⟩
      (PaidCayleyInitSource.budget D K H q r t d) := by
  have ha : ∀ q r t d, Runs A (PaidCayleyInitSource.input q r t d)
      (RedundantGridTable.encode (CayleyInitData.angle q r t d))
      (PaidCayleyInitSource.angleTime D K H q r t d) (PaidCayleyInitSource.angleTime D K H q r t d) := by
    intro q r t d
    simpa only [PaidCayleyInitSource.input, PaidCayleyInput.input, PaidAngleInput.input,
      List.append_assoc] using hA q r t d
  simpa only [PaidCayleyInitSource.input, PaidCayleyInput.input, PaidAngleInput.input,
    List.append_assoc] using PaidCayleyInitSource.source_exec A P V D K H ha hP hV q r t d

-- Exact original unreduced Gaussian fields, including q=0 and r<t.
example (q r t d : ℕ) :
    PaidCayleyInitSource.finalState q r t d PaidCayleyInitSource.outputSlot =
      (GaussianCodec.encode (RedundantCayley.init
        (RedundantCayley.smallAngle q ((r : ℤ) - t) d) d)).reverse := by
  simpa only [CayleyInitData.model, CayleyInitData.angle, PaidSmallAngleSource.angle,
    PaidSmallAngleSource.indexValue] using PaidCayleyInitSource.output q r t d

example (q r t d : ℕ) :
    PaidCayleyInitSource.finalState q r t d PaidCayleyInitSource.countSlot = (natBits d).reverse :=
  PaidCayleyInitSource.count_preserved q r t d

-- The three used output banks are the only permitted changes to the core.
example (q r t d : ℕ) (k : PaidCayleyNumerators.Slot)
    (hd : k ≠ PaidCayleyNumerators.denSlot) (hr : k ≠ PaidCayleyNumerators.realNumSlot)
    (hi : k ≠ PaidCayleyNumerators.imagNumSlot) :
    PaidCayleyInitSource.finalState q r t d (PaidCayleyInitSource.coreCode k) =
      PaidCayleyNumerators.finalState (CayleyInitData.argument q r t d) k :=
  PaidCayleyInitSource.core_residual q r t d k hd hr hi

example : Fintype PaidCayleyInitSource.Slot := inferInstance
example : Fintype (PaidCayleyInitSource.Label 0 0 0) := inferInstance
noncomputable example : Fintype PaidCayleyInitSource.Local := inferInstance

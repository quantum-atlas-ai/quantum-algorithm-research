import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPhaseSource
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

-- Four canonical natural words are the entire physical initial state.
example {qA qP qV qL : ℕ} (q r t d : ℕ) :
 (PaidCayleyPhaseSource.initial (qA:=qA) (qP:=qP) (qV:=qV) (qL:=qL) q r t d).stk =
 Function.update (fun _ => []) PaidCayleyPhaseSource.rawSlot
  (natBits q ++ (natBits r ++ (natBits t ++ natBits d))).reverse := rfl

example {qA qP qV qL : ℕ}
 (A : TM0.Machine Symbol (Fin (qA+1)))
 (P : TM0.Machine Symbol (Fin (qP+1)))
 (V : TM0.Machine Symbol (Fin (qV+1)))
 (L : TM0.Machine Symbol (Fin (qL+1))) (D K H J G : ℕ)
 (hA : ∀ q r t d,Runs A (natBits q ++ (natBits r ++ (natBits t ++ natBits d)))
   (RedundantGridTable.encode (RedundantCayley.smallAngle q ((r:ℤ)-t) d))
   (PaidCayleyInitSource.angleTime D K H q r t d)
   (PaidCayleyInitSource.angleTime D K H q r t d))
 (hP : ∀ d,Runs P (natBits d) (RedundantGridTable.encode (ofNat (2*2^d)))
   (PaidCayleyInitSource.denominatorTime H d) (PaidCayleyInitSource.denominatorTime H d))
 (hV : ∀ x y : Frac,Runs V (RedundantGridTable.encode x++RedundantGridTable.encode y)
   (RedundantGridTable.encode (div x y)) (PaidCayleyInitSource.divTime H x y)
   (PaidCayleyInitSource.divTime H x y))
 (hL : ∀ n b (z : RedundantCayley.Gaussian),RedundantCayley.PairBound b z →
   Runs L (natBits n++framed (GaussianCodec.encode z)) (GaussianCodec.encode (RedundantCayley.loop z n))
   (J*(GaussianIterationSize.sizeBase G b n)^2) (J*(GaussianIterationSize.sizeBase G b n)^2))
 (q r t d : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidCayleyPhaseSource.program A P V L)
  (TM2.init PaidCayleyPhaseSource.rawSlot
   (natBits q ++ (natBits r ++ (natBits t ++ natBits d))).reverse)
  ⟨none,default,PaidCayleyPhaseSource.finalState q r t d⟩
  (PaidCayleyInitSource.budget D K H q r t d +
   PaidCayleyPhaseInput.budget d
    (GaussianCodec.encode (RedundantCayley.init (RedundantCayley.smallAngle q ((r:ℤ)-t) d) d)) +
   Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
    (natBits (d+3) ++ framed
     (GaussianCodec.encode (RedundantCayley.init (RedundantCayley.smallAngle q ((r:ℤ)-t) d) d))).length
    (J*(GaussianIterationSize.sizeBase G (CayleyInitData.pairBound q r t d) (d+3))^2) + 1) :=
 PaidCayleyPhaseSource.source_exec A P V L D K H J G hA hP hV hL q r t d

example (q r t d : ℕ) :
 PaidCayleyPhaseSource.finalState q r t d PaidCayleyPhaseSource.outputSlot =
  (GaussianCodec.encode (RedundantCayley.phaseData q ((r:ℤ)-t) d)).reverse :=
 PaidCayleyPhaseSource.output q r t d

example (q r t d : ℕ) (k : PaidCayleyInitSource.Slot)
 (hc : k ≠ PaidCayleyInitSource.countSlot) (ho : k ≠ PaidCayleyInitSource.outputSlot) :
 PaidCayleyPhaseSource.finalState q r t d (.init k) =
  PaidCayleyInitSource.finalState q r t d k :=
 PaidCayleyPhaseSource.init_residual q r t d k hc ho

example : PaidCayleyPhaseSource.rawSlot ≠ PaidCayleyPhaseSource.outputSlot := by decide
example : PaidCayleyPhaseSource.prepCode PaidCayleyPhaseInput.countSlot =
 .init PaidCayleyInitSource.countSlot := rfl
example : PaidCayleyPhaseSource.prepCode PaidCayleyPhaseInput.wordSlot =
 .init PaidCayleyInitSource.outputSlot := rfl
example : PaidCayleyPhaseSource.prepCode PaidCayleyPhaseInput.outputSlot =
 .loop Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot := rfl

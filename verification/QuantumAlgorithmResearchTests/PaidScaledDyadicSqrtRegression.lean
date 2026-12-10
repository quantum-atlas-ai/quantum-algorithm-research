import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScaledDyadicSqrt
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Qatlib Turing

open QuantumAlgorithmResearch.QuantumMaxCutConstructive Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
namespace QuantumAlgorithmResearchTests.PaidScaledDyadicSqrtRegression

-- Fixed child machines receive the physically produced original-codec words.
example {qA qD qU qP : ℕ}
 (A : TM0.Machine Symbol (Fin (qA+1))) (D : TM0.Machine Symbol (Fin (qD+1)))
 (U : TM0.Machine Symbol (Fin (qU+1))) (P : TM0.Machine Symbol (Fin (qP+1)))
 (j : ℕ) (q s : Frac) (tA sA tD sD tU sU tP sP : ℕ)
 (hA : Runs A (RedundantGridTable.encode s) (RedundantGridTable.encode (mul s s)) tA sA)
 (hD : Runs D (RedundantGridTable.encode q++RedundantGridTable.encode (mul s s))
  (RedundantGridTable.encode (div q (mul s s))) tD sD)
 (hU : Runs U (natBits j++RedundantGridTable.encode (div q (mul s s)))
  (RedundantGridTable.encode (DyadicSqrtColdUpper.endpoint (div q (mul s s)) j)) tU sU)
 (hP : Runs P (RedundantGridTable.encode s++RedundantGridTable.encode (DyadicSqrtColdUpper.endpoint (div q (mul s s)) j))
  (RedundantGridTable.encode (mul s (DyadicSqrtColdUpper.endpoint (div q (mul s s)) j))) tP sP) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidScaledDyadicSqrt.program A D U P)
  (TM2.init PaidScaledDyadicSqrt.rawSlot (natBits j++(RedundantGridTable.encode q++RedundantGridTable.encode s)).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidScaledDyadicSqrt.outputSlot
   (RedundantGridTable.encode (mul s (DyadicSqrtColdUpper.endpoint (div q (mul s s)) j))).reverse⟩
  (PaidScaledDyadicSqrt.budget j q s tA tD tU tP) :=
 PaidScaledDyadicSqrt.source_exec A D U P j q s tA sA tD sD tU sU tP sP hA hD hU hP

example (j : ℕ) (q s : Frac) (tA tD tU tP : ℕ) : PaidScaledDyadicSqrt.budget j q s tA tD tU tP=
 PaidScaledDyadicInput.budget j q s+
 PaidWordCopy.budget (RedundantGridTable.encode s)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode s).length tA+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode q) (RedundantGridTable.encode (mul s s)) tD+
 PaidIndexedScoreInputPack.budget (natBits j) (RedundantGridTable.encode (div q (mul s s))) [] []+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits j++RedundantGridTable.encode (div q (mul s s))).length tU+
 PaidBinaryMachineCall.budget (RedundantGridTable.encode s)
  (RedundantGridTable.encode (DyadicSqrtColdUpper.endpoint (div q (mul s s)) j)) tP+1 := rfl

example (j : ℕ) (q s : Frac) :
 PaidScaledDyadicSqrt.finalState j q s PaidScaledDyadicSqrt.outputSlot=
 (RedundantGridTable.encode (mul s (DyadicSqrtColdUpper.endpoint (div q (mul s s)) j))).reverse :=
 PaidScaledDyadicSqrt.output_slot j q s

end QuantumAlgorithmResearchTests.PaidScaledDyadicSqrtRegression

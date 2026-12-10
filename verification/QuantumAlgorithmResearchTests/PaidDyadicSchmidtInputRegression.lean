import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSchmidtInput
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidDyadicSchmidtInputRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational DyadicSchmidtData PaidDyadicSchmidtInput

-- The physical source consumes the encoded accuracy field and preserves both
-- vector words; the child result and both time/space bounds are genuine inputs.
example {q : ℕ} (D : TM0.Machine Symbol (Fin (q+1)))
 (z rho : Frac) (x y : Vec) (time space : ℕ)
 (hD:Runs D (RedundantGridTable.encode z) (natBits (N z)) time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program D) (initial z rho x y)
  ⟨none,default,finalState z rho x y⟩ (budget z rho x y time) :=
 source_exec D z rho x y time space hD

example (z rho : Frac) (x y : Vec) : PaidDyadicSchmidtInput.input z rho x y =
 RedundantGridTable.encode z++(RedundantGridTable.encode rho++
  (VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)) := by
 simp only [PaidDyadicSchmidtInput.input,DyadicSchmidtData.input,GaussianCodec.encode,List.append_assoc]

example (z rho : Frac) (x y : Vec) : output z rho x y =
 natBits (DyadicAccuracyData.denominator z)++(RedundantGridTable.encode rho++
  (VectorNormRadiusData.encode x++VectorNormRadiusData.encode y)) := by
 simpa only [N,body_eq,tailWord] using output_eq z rho x y

example (z rho : Frac) (x y : Vec) (time : ℕ) : budget z rho x y time =
 GaussianPrefixInput.budget (z,rho) (tailWord x y)+20*(1+(tailWord x y).length)^2+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode rho).reverse (tailWord x y).reverse+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode z).length time+
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (natBits (N z)).reverse (body rho x y).reverse+1 := rfl

example (z rho : Frac) (x y : Vec) :
 finalState z rho x y outputSlot=(SchmidtReciprocalData.input (N z) rho x y).reverse :=
 output_only z rho x y
example (z rho : Frac) (x y : Vec) (k : Slot) (h:k≠outputSlot) : finalState z rho x y k=[] :=
 outside z rho x y k h

-- Cancellation and a negative denominator are preserved as original bytes.
def cancelled : Frac := ⟨(7,7),(2,9),by decide⟩
def signed : Frac := ⟨(0,1),(0,2),by decide⟩
def left : Vec | 0=>cancelled | 1=>signed | _=>ofNat 1
def right : Vec | 0=>signed | 1=>ofNat 0 | _=>cancelled
example : PaidDyadicSchmidtInput.input cancelled signed left right =
 RedundantGridTable.encode cancelled++(RedundantGridTable.encode signed++
  (VectorNormRadiusData.encode left++VectorNormRadiusData.encode right)) := by
 simp only [PaidDyadicSchmidtInput.input,DyadicSchmidtData.input,GaussianCodec.encode,List.append_assoc]
example : output cancelled signed left right =
 natBits (N cancelled)++(RedundantGridTable.encode signed++
  (VectorNormRadiusData.encode left++VectorNormRadiusData.encode right)) := by
 simpa only [body_eq,tailWord] using output_eq cancelled signed left right

end QuantumAlgorithmResearchTests.PaidDyadicSchmidtInputRegression

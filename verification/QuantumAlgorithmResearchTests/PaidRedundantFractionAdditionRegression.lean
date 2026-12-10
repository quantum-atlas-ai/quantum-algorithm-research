import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionAddition
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearchTests.PaidRedundantFractionAdditionRegression
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

/-- Literal raw contract: the same machine and coefficient precede both
fractions. Neither intermediate arithmetic tapes nor Runs are inputs. -/
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
    ∀ x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac, Runs M (RedundantGridTable.encode x++RedundantGridTable.encode y)
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y))
      (coef*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^6)
      (coef*(1+(RedundantGridTable.encode x++RedundantGridTable.encode y).length)^6) :=
  PaidRedundantFractionAddition.raw_addition

/-- The stored numerator may cancel and the denominator may be negative.
The output is the exact original add, rather than a reduced rational codec. -/
def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(5,5),(2,7),by decide⟩
def signed : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(2,9),(1,4),by decide⟩

example : (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add cancelled signed).num=(92,57) ∧ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add cancelled signed).den=(30,15) := by
  decide

example : PaidRedundantFractionAddition.output cancelled signed =
    natBits 92++(natBits 57++(natBits 30++natBits 15)) := by
  rfl

example : PaidFractionAdditionFullPipeline.outputOfFractions cancelled signed (.emit .output)=
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add cancelled signed)).reverse :=
  PaidFractionAdditionFullPipeline.outputOfFractions_encode_add cancelled signed

example : PaidRedundantFractionAddition.output (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)=
    natBits 0++(natBits 0++(natBits 1++natBits 0)) := by rfl

example (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add x y)).length ≤
    16*(RedundantGridTable.encode x++RedundantGridTable.encode y).length+28 :=
  PaidRedundantFractionAddition.output_length x y

end QuantumAlgorithmResearchTests.PaidRedundantFractionAdditionRegression

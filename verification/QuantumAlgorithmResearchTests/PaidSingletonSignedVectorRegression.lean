import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonSignedVector
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.PaidSingletonSignedVectorRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SingletonSignedVectorData PaidSingletonSignedVector

def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(2,9),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(6,0),(0,2),by decide⟩
def exampleVector : Vec | 0=>cancelled | 1=>negativeDen | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1

example : input true exampleVector = true::VectorNormRadiusData.encode exampleVector := rfl
example : output true exampleVector = VectorNormRadiusData.encode exampleVector := rfl
example : output false exampleVector = RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg cancelled)++
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg negativeDen)++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1))) := rfl
example : signed false exampleVector 0=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg cancelled := rfl
example : signed true exampleVector 1=negativeDen := rfl

-- Each branch physically ends with the target in the sole output stack.
example (b : Bool) (x : Vec) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial b x) ⟨none,default,finalState b x⟩ (budget b x) := source_exec b x
example (b : Bool) (x : Vec) : finalState b x outputSlot=(output b x).reverse := output_only b x
example (b : Bool) (x : Vec) (k : Slot) (h:k≠outputSlot) : finalState b x k=[] := by
 simp [finalState,h]

-- One machine handles both labels with the actual input and exact output.
example : ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<c ∧
 ∀ (b : Bool) (x : Vec), Runs M (input b x) (output b x)
  (c*(1+(input b x).length)^2) (c*(1+(input b x).length)^2) := raw_signed

end QuantumAlgorithmResearchTests.PaidSingletonSignedVectorRegression

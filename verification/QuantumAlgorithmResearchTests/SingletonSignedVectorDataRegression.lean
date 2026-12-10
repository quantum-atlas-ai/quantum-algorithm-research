import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonSignedVectorData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.SingletonSignedVectorDataRegression
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SingletonSignedVectorData

def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(7,7),(2,9),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(6,0),(0,2),by decide⟩
def sample : Vec | 0=>cancelled | 1=>negativeDen | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2

example : label true=0 := rfl
example : label false=1 := rfl
example : signed true sample 1=negativeDen := rfl
example : signed false sample 0=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg cancelled := rfl
example : signed false sample 1=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg negativeDen := rfl
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (signed false sample 0)=0 := by
 change Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg cancelled)=0
 rw [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_neg]
 norm_num [cancelled,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (signed false sample 1)=3 := by
 change Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg negativeDen)=3
 rw [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_neg]
 norm_num [negativeDen,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
example (a : ℕ) (bits : Reg a) :
 label ((FiniteBinaryCoin.counted DyadicSingletonPreparation.singletonCDF a bits).1)=
 DyadicSingletonPreparation.coinLabel a bits := label_counted a bits
example (b : Bool) (x : Vec) : VectorNormRadiusData.values (signed b x)=
 RationalFrameCoordinates.signedRaw (VectorNormRadiusData.values x) (label b) := values_signed b x
example (b : Bool) (x : Vec) :
 RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values (signed b x)) =
 RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) := norm_signed b x
example (b : Bool) (x : Vec) : (output b x).length=(VectorNormRadiusData.encode x).length := output_length b x
example (b : Bool) (x : Vec) : (input b x).length=1+(output b x).length := input_length b x
example (b : Bool) (x : Vec) (rho : ℚ) (hρ:0<rho)
 (hlo:rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)) :
 spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values (signed b x))) =
 UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label b) :=
 singleton_target b x rho hρ hlo
end QuantumAlgorithmResearchTests.SingletonSignedVectorDataRegression

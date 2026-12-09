import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormRadiusData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSingletonPreparation
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! The actual counted singleton bit chooses the sign of the original stored
vector. A true bit is label zero; false is label one and negates each stored
fraction without normalizing it. This layer supplies no sampling machine. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonSignedVectorData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Vec := VectorNormRadiusData.Vec

def label (b : Bool) : Fin 2 := if b then 0 else 1
def signed (b : Bool) (x : Vec) : Vec := fun i => if b then x i else Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (x i)
def input (b : Bool) (x : Vec) := [b]++VectorNormRadiusData.encode x
def output (b : Bool) (x : Vec) := VectorNormRadiusData.encode (signed b x)

theorem label_counted (a : ℕ) (bits : Reg a) :
 label ((FiniteBinaryCoin.counted DyadicSingletonPreparation.singletonCDF a bits).1) =
 DyadicSingletonPreparation.coinLabel a bits := rfl

theorem values_signed (b : Bool) (x : Vec) :
 VectorNormRadiusData.values (signed b x)=
 RationalFrameCoordinates.signedRaw (VectorNormRadiusData.values x) (label b) := by
 funext i
 cases b <;> simp [signed,label,VectorNormRadiusData.values,RationalFrameCoordinates.signedRaw,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_neg]

theorem norm_signed (b : Bool) (x : Vec) :
 RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values (signed b x)) =
 RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) := by
 rw [values_signed]
 cases b <;> simp [label,RationalFrameCoordinates.signedRaw,RationalDirectionIntervals.rationalNormSq]

/-- Under the original nonzero-direction hypotheses the signed frame is the
literal singleton target, including its chart-dependent phase convention. -/
theorem singleton_target (b : Bool) (x : Vec) (rho : ℚ) (hρ:0<rho)
 (hlo:rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)) :
 spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values (signed b x))) =
 UPMMacroPreparation.singletonGate (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)) (label b) := by
 rw [values_signed,RationalFrameCoordinates.exactDirection_signed (VectorNormRadiusData.values x) rho hρ hlo (label b)]
 rfl

theorem encode_neg_length (z : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg z)).length=(RedundantGridTable.encode z).length := by
 simp only [RedundantGridTable.encode,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.neg,List.length_append]
 omega

theorem output_length (b : Bool) (x : Vec) : (output b x).length=(VectorNormRadiusData.encode x).length := by
 cases b with
 | false =>
  simp only [output,VectorNormRadiusData.encode,signed,Bool.false_eq_true,↓reduceIte,List.length_append,encode_neg_length]
 | true => rfl

theorem input_length (b : Bool) (x : Vec) : (input b x).length=1+(output b x).length := by
 rw [output_length]
 simp only [input,List.length_append,List.length_singleton]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonSignedVectorData

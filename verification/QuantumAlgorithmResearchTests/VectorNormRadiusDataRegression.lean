import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormRadiusData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
namespace QuantumAlgorithmResearchTests.VectorNormRadiusDataRegression

example (x : VectorNormRadiusData.Vec) : value (VectorNormRadiusData.norm x)=
 RationalDirectionIntervals.rationalNormSq (fun i=>value (x i)) := VectorNormRadiusData.norm_value x
example (x : VectorNormRadiusData.Vec) : value (VectorNormRadiusData.radius x)=
 RationalFrameCoordinates.radius (fun i=>value (x i)) := VectorNormRadiusData.radius_value x
example (x : VectorNormRadiusData.Vec) :
 0<value (VectorNormRadiusData.radius x) ∧ value (VectorNormRadiusData.norm x)≤value (VectorNormRadiusData.radius x)^2 :=
 ⟨VectorNormRadiusData.radius_pos x,VectorNormRadiusData.norm_le_radius_sq x⟩
example (x : VectorNormRadiusData.Vec) (i : Fin 3) :
 Bound (VectorNormRadiusData.encode x).length (x i) ∧
 Bound (VectorNormRadiusData.encode x).length (VectorNormRadiusData.absFrac (x i)) ∧
 Bound (2*(VectorNormRadiusData.encode x).length+1) (VectorNormRadiusData.square x i) :=
 ⟨VectorNormRadiusData.coordinate_bound x i,VectorNormRadiusData.abs_bound x i,VectorNormRadiusData.square_bound x i⟩
example (x : VectorNormRadiusData.Vec) :
 Bound (6*(VectorNormRadiusData.encode x).length+7) (VectorNormRadiusData.norm x) ∧
 Bound (3*(VectorNormRadiusData.encode x).length+7) (VectorNormRadiusData.radius x) :=
 ⟨VectorNormRadiusData.norm_bound x,VectorNormRadiusData.radius_bound x⟩
example (x : VectorNormRadiusData.Vec) :
 (RedundantGridTable.encode (VectorNormRadiusData.norm x)++RedundantGridTable.encode (VectorNormRadiusData.radius x)).length≤
 10000*(1+(RedundantGridTable.encode (x 0)++(RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 2))).length) :=
 VectorNormRadiusData.output_length x

def cancelled : Frac := ⟨(5,5),(2,7),by decide⟩
def negativeDen : Frac := ⟨(6,0),(0,2),by decide⟩
def exampleVector : VectorNormRadiusData.Vec := ![ofNat 3,ofInt (-4),cancelled]
example : VectorNormRadiusData.absFrac cancelled=cancelled := by decide
example : (VectorNormRadiusData.absFrac negativeDen).num=(0,6) := by decide
example : (VectorNormRadiusData.absFrac negativeDen).den=(0,2) := by decide
example : value (VectorNormRadiusData.norm exampleVector)=25 := by
 have h0:value (exampleVector 0)=3:=by change value (ofNat 3)=3;norm_num [value_ofNat]
 have h1:value (exampleVector 1)= -4:=by change value (ofInt (-4))= -4;norm_num [value_ofInt]
 have h2:value (exampleVector 2)=0:=by change value cancelled=0;norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,cancelled]
 rw [VectorNormRadiusData.norm_value]
 simp only [RationalDirectionIntervals.rationalNormSq,Fin.sum_univ_three,VectorNormRadiusData.values,h0,h1,h2]
 norm_num
example : value (VectorNormRadiusData.radius exampleVector)=8 := by
 have h0:value (exampleVector 0)=3:=by change value (ofNat 3)=3;norm_num [value_ofNat]
 have h1:value (exampleVector 1)= -4:=by change value (ofInt (-4))= -4;norm_num [value_ofInt]
 have h2:value (exampleVector 2)=0:=by change value cancelled=0;norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,cancelled]
 rw [VectorNormRadiusData.radius_value]
 simp only [RationalFrameCoordinates.radius,Fin.sum_univ_three,VectorNormRadiusData.values,h0,h1,h2]
 norm_num
example : VectorNormRadiusData.output exampleVector=
 RedundantGridTable.encode (VectorNormRadiusData.norm exampleVector)++
 RedundantGridTable.encode (VectorNormRadiusData.radius exampleVector) := rfl

end QuantumAlgorithmResearchTests.VectorNormRadiusDataRegression

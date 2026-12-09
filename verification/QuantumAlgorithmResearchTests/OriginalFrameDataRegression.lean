import QuantumAlgorithmResearch.QuantumMaxCutConstructive.OriginalFrameData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
namespace QuantumAlgorithmResearchTests.OriginalFrameDataRegression
open OriginalFrameData

-- Only rho/delta and the original vector are external. The fuel triplet and
-- its codec are distinguished, and the radius is the actual redundant object.
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : input rho delta x=
 (RedundantGridTable.encode rho++RedundantGridTable.encode delta)++VectorNormRadiusData.encode x := rfl
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : fuelInput rho delta x=
 RedundantGridTable.encode rho++(RedundantGridTable.encode (VectorNormRadiusData.radius x)++RedundantGridTable.encode delta) :=
 fuelInput_eq rho delta x
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : count rho delta x=
 FuelRatioData.target (fuelTriplet rho delta x) := count_eq_target rho delta x
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : frameInput rho delta x=
 natBits (count rho delta x)++VectorNormRadiusData.encode x := rfl

-- Byte identity is with the stored matrix, without a free `ofRat` conversion.
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : output rho delta x=MatrixCodec.encode (matrix rho delta x) :=
 output_eq_encode rho delta x
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : output rho delta x=
 GaussianCodec.encode (matrix rho delta x 0 0)++GaussianCodec.encode (matrix rho delta x 0 1)++
 GaussianCodec.encode (matrix rho delta x 1 0)++GaussianCodec.encode (matrix rho delta x 1 1) :=
 output_entries rho delta x
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : RedundantPellSelection.valuesMatrix (matrix rho delta x)=
 RationalFrameCoordinates.data (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) := valuesMatrix_eq_data rho delta x
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (u v : Fin 2) :
 RedundantCayley.values (matrix rho delta x u v)=
 RationalFrameCoordinates.data (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) u v := by
 exact congrFun (congrFun (valuesMatrix_eq_data rho delta x) u) v

example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) (hrho:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (hdelta:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta)
 (hlo:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i))) :
 PellRationalSelection.Approximates (RedundantPellSelection.valuesMatrix (matrix rho delta x))
 (spinorFrame (RationalDirectionIntervals.exactDirection (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)))) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ) :=
 accuracy rho delta x hrho hdelta hlo

example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (VectorNormRadiusData.output x).length ≤ 2*width (input rho delta x).length ∧
 (RedundantGridTable.encode (radiusFrac x)).length ≤ width (input rho delta x).length ∧
 (fuelInput rho delta x).length ≤ 2*width (input rho delta x).length :=
 ⟨normRadius_length rho delta x,radius_length rho delta x,fuelInput_length rho delta x⟩
example (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 count rho delta x ≤ FuelRatioData.width (2*VectorNormRadiusData.width (input rho delta x).length) ∧
 (natBits (count rho delta x)).length ≤ 2*fuelBound (input rho delta x).length+1 ∧
 (frameInput rho delta x).length ≤ frameWidth (input rho delta x).length ∧
 (output rho delta x).length ≤ outputWidth (input rho delta x).length :=
 ⟨count_bound rho delta x,count_length rho delta x,frameInput_length rho delta x,output_length rho delta x⟩
example {m n : ℕ} (h:m ≤ n) : width m ≤ width n ∧ fuelBound m ≤ fuelBound n ∧
 frameWidth m ≤ frameWidth n ∧ outputWidth m ≤ outputWidth n :=
 ⟨width_mono h,fuelBound_mono h,frameWidth_mono h,outputWidth_mono h⟩

def axis : Vec | 0=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0 | 1=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0 | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1
example : count (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) axis=5 := by
 rw [count_eq_fuel]
 norm_num [RationalFrameCoordinates.fuel,RationalFrameCoordinates.radius,Fin.sum_univ_three,
  VectorNormRadiusData.values,axis,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example (x : Vec) : count (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) x=3 := by
 norm_num [count,RationalFrameCoordinates.fuel,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : count rho (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) x=0 := by
 norm_num [count,RationalFrameCoordinates.fuel,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]

def negativeDenOne : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(0,2),(0,2),by decide⟩
def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(5,5),(2,7),by decide⟩
example (x : Vec) : input negativeDenOne cancelled x=
 ((natBits 0++natBits 2++natBits 0++natBits 2)++
  (natBits 5++natBits 5++natBits 2++natBits 7))++VectorNormRadiusData.encode x := rfl
example (x : Vec) : count negativeDenOne cancelled x=0 := by
 have hd:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value cancelled=0:=by norm_num [cancelled,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value]
 simp only [count,hd,RationalFrameCoordinates.fuel,div_zero,Nat.ceil_zero,Nat.clog_zero_right]

-- Positivity and the original norm lower bound concern only this certificate;
-- the value identity and widths above cover zero and signed inputs as well.
example : PellRationalSelection.Approximates (matrixValues (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) axis)
 (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values axis))) (1:ℝ) := by
 have h:=accuracy (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) axis (by norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]) (by norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]) (by
  norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,RationalDirectionIntervals.rationalNormSq,Fin.sum_univ_three,VectorNormRadiusData.values,axis])
 simpa only [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,Nat.cast_one,Rat.cast_one] using h

end QuantumAlgorithmResearchTests.OriginalFrameDataRegression

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorFrameResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FuelRatioData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixCodec
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Exact original frame data at its original computed precision. The external
word contains rho, delta and three original vector fractions. Radius, fuel and
all matrix representatives are proof-side objects for actual producer contracts;
this module itself claims no machine. The output remains a redundant codec,
whose interpreted entries equal the original rational data without `ofRat`. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.OriginalFrameData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Vec := VectorNormRadiusData.Vec

def input (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := GaussianCodec.encode (rho,delta)++VectorNormRadiusData.encode x
def radiusFrac (x : Vec) := VectorNormRadiusData.radius x
def fuelTriplet (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : FuelRatioData.Vec := ![rho,radiusFrac x,delta]
def fuelInput (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := FuelRatioData.encode (fuelTriplet rho delta x)
def count (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := RationalFrameCoordinates.fuel (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (radiusFrac x)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta)
def frameInput (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := VectorFrameResources.input (count rho delta x) x
def output (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := VectorFrameResources.output (count rho delta x) x
def matrix (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : MatrixCodec.Matrix :=
 FrameMatrixData.matrixOfParts (FrameMatrixData.frameParts (count rho delta x)
  (DirectionChartData.direction x (count rho delta x)))
def matrixValues (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) := RedundantPellSelection.valuesMatrix (matrix rho delta x)
def width (n : ℕ) := VectorNormRadiusData.width n
def fuelBound (n : ℕ) := FuelRatioData.width (2*width n)
def frameWidth (n : ℕ) := n+2*fuelBound n+1
def outputWidth (n : ℕ) := FrameMatrixData.width
 (DirectionChartData.width (frameWidth n) (fuelBound n)) (fuelBound n)

theorem fuelInput_eq (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : fuelInput rho delta x=
 RedundantGridTable.encode rho++(RedundantGridTable.encode (radiusFrac x)++RedundantGridTable.encode delta) := rfl

theorem count_eq_target (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 count rho delta x=FuelRatioData.target (fuelTriplet rho delta x) :=
 (FuelRatioData.target_eq_fuel (fuelTriplet rho delta x)).symm

theorem count_eq_fuel (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : count rho delta x=
 RationalFrameCoordinates.fuel (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (RationalFrameCoordinates.radius (VectorNormRadiusData.values x)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) := by
 rw [count,radiusFrac,VectorNormRadiusData.radius_value]

theorem output_entries (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : output rho delta x=
 GaussianCodec.encode (matrix rho delta x 0 0)++GaussianCodec.encode (matrix rho delta x 0 1)++
 GaussianCodec.encode (matrix rho delta x 1 0)++GaussianCodec.encode (matrix rho delta x 1 1) :=
 VectorFrameResources.output_entries (count rho delta x) x

theorem output_eq_encode (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : output rho delta x=MatrixCodec.encode (matrix rho delta x) := by
 rw [output_entries]
 simp only [MatrixCodec.encode,List.append_assoc]

/-- All four entries are the exact original executed data at the original
fuel. This is value equality, not a normalized-field codec identity. -/
theorem valuesMatrix_eq_data (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : matrixValues rho delta x=
 RationalFrameCoordinates.data (VectorNormRadiusData.values x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) := by
 funext u v
 change RedundantCayley.values (FrameMatrixData.matrixOfParts
  (FrameMatrixData.frameParts (count rho delta x) (DirectionChartData.direction x (count rho delta x))) u v)=_
 rw [FrameMatrixData.valueMatrix,count_eq_fuel]
 rfl

theorem accuracy (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec)
 (hrho:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (hdelta:0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta)
 (hlo:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)) :
 PellRationalSelection.Approximates (matrixValues rho delta x)
  (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ) := by
 rw [valuesMatrix_eq_data]
 exact RationalFrameCoordinates.data_accuracy (VectorNormRadiusData.values x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) hrho hdelta hlo

theorem input_lengths (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (RedundantGridTable.encode rho).length ≤ (input rho delta x).length ∧
 (RedundantGridTable.encode delta).length ≤ (input rho delta x).length ∧
 (VectorNormRadiusData.encode x).length ≤ (input rho delta x).length := by
 simp only [input,GaussianCodec.encode,List.length_append]
 omega

theorem rho_delta_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (GaussianCodec.encode (rho,delta)).length ≤ (input rho delta x).length := by
 simp only [input,List.length_append]
 omega

theorem normRadius_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (VectorNormRadiusData.output x).length ≤ 2*width (input rho delta x).length := by
 have ho:=VectorNormRadiusData.output_length x
 have hw:=VectorNormRadiusData.width_mono (input_lengths rho delta x).2.2
 unfold width
 omega

theorem radius_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (RedundantGridTable.encode (radiusFrac x)).length ≤ width (input rho delta x).length :=
 (VectorNormRadiusData.radius_length x).trans (VectorNormRadiusData.width_mono (input_lengths rho delta x).2.2)

theorem fuelInput_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (fuelInput rho delta x).length ≤ 2*width (input rho delta x).length := by
 have hr:=radius_length rho delta x
 have hp:=rho_delta_length rho delta x
 have hn:(input rho delta x).length ≤ width (input rho delta x).length:=by
  unfold width VectorNormRadiusData.width
  omega
 rw [fuelInput_eq]
 simp only [List.length_append]
 simp only [GaussianCodec.encode,List.length_append] at hp
 omega

theorem count_bound (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : count rho delta x ≤ fuelBound (input rho delta x).length := by
 have h:=FuelRatioData.fuel_bound (fuelTriplet rho delta x)
 exact h.trans (FuelRatioData.width_mono (fuelInput_length rho delta x))

theorem count_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (natBits (count rho delta x)).length ≤ 2*fuelBound (input rho delta x).length+1 := by
 have h:=TM.Counter.bits_length_le (count rho delta x)
 have hc:=count_bound rho delta x
 rw [natBits_length]
 omega

theorem frameInput_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (frameInput rho delta x).length ≤ frameWidth (input rho delta x).length := by
 have hc:=count_length rho delta x
 have hx:=(input_lengths rho delta x).2.2
 change (natBits (count rho delta x)++VectorNormRadiusData.encode x).length ≤ _
 simp only [List.length_append,frameWidth]
 omega

theorem output_length (rho delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) :
 (output rho delta x).length ≤ outputWidth (input rho delta x).length := by
 have ho:=FrameMatrixData.encode_length (count rho delta x) (DirectionChartData.direction x (count rho delta x))
 have hd:=DirectionChartData.direction_output_length (count rho delta x) x
 change (FrameMatrixData.input (count rho delta x) (DirectionChartData.direction x (count rho delta x))).length ≤
  DirectionChartData.width (frameInput rho delta x).length (count rho delta x) at hd
 have hf:=DirectionChartData.width_mono (frameInput_length rho delta x) (count_bound rho delta x)
 exact ho.trans (FrameMatrixData.width_mono (hd.trans hf) (count_bound rho delta x))

theorem width_mono {m n : ℕ} (h:m ≤ n) : width m ≤ width n := VectorNormRadiusData.width_mono h
theorem fuelBound_mono {m n : ℕ} (h:m ≤ n) : fuelBound m ≤ fuelBound n :=
 FuelRatioData.width_mono (Nat.mul_le_mul_left 2 (width_mono h))
theorem frameWidth_mono {m n : ℕ} (h:m ≤ n) : frameWidth m ≤ frameWidth n := by
 have hf:=fuelBound_mono h
 unfold frameWidth
 omega
theorem outputWidth_mono {m n : ℕ} (h:m ≤ n) : outputWidth m ≤ outputWidth n :=
 FrameMatrixData.width_mono (DirectionChartData.width_mono (frameWidth_mono h) (fuelBound_mono h)) (fuelBound_mono h)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.OriginalFrameData

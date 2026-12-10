import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormRadiusData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
/-! Stored-field data for the original rational precision ratio. The three
coordinates are rho, R and delta in that order. All divisions are total and
all arithmetic preserves its redundant representative; no host conversion or
machine production is claimed by these value and bit-width bridges. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FuelRatioData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

abbrev Vec := VectorNormRadiusData.Vec
def encode (x : Vec) := VectorNormRadiusData.encode x
def quotient (x : Vec) := div (x 1) (x 0)
def plus (x : Vec) := add (quotient x) (ofNat 1)
def scaled (x : Vec) := mul (ofNat 8) (plus x)
def ratio (x : Vec) := div (scaled x) (x 2)
def output (x : Vec) := RedundantGridTable.encode (ratio x)
def target (x : Vec) := ClogCeilData.target (ratio x)
def quotientInput (x : Vec) := RedundantGridTable.encode (x 1)++RedundantGridTable.encode (x 0)
def plusInput (x : Vec) := RedundantGridTable.encode (quotient x)++RedundantGridTable.encode (ofNat 1)
def scaledInput (x : Vec) := RedundantGridTable.encode (ofNat 8)++RedundantGridTable.encode (plus x)
def ratioInput (x : Vec) := RedundantGridTable.encode (scaled x)++RedundantGridTable.encode (x 2)
def width (n : ℕ) := 10000*(1+n)

theorem quotient_value (x : Vec) : value (quotient x)=value (x 1)/value (x 0) := value_div _ _
theorem plus_value (x : Vec) : value (plus x)=value (x 1)/value (x 0)+1 := by
 simp only [plus,value_add,quotient_value,value_ofNat]
 norm_num
theorem scaled_value (x : Vec) : value (scaled x)=8*(value (x 1)/value (x 0)+1) := by
 simp only [scaled,value_mul,plus_value,value_ofNat]
 norm_num
theorem ratio_value (x : Vec) : value (ratio x)=8*(value (x 1)/value (x 0)+1)/value (x 2) := by
 simp only [ratio,value_div,scaled_value]

/-- The original ceiling logarithm, even when rho or delta has value zero. -/
theorem target_eq_fuel (x : Vec) : target x=RationalFrameCoordinates.fuel (value (x 0)) (value (x 1)) (value (x 2)) := by
 rw [target,ClogCeilData.target,ratio_value]
 rfl

theorem fuel_eq_target (x : Vec) : RationalFrameCoordinates.fuel (value (x 0)) (value (x 1)) (value (x 2))=
 ClogCeilData.target (ratio x) := (target_eq_fuel x).symm

theorem input_lengths (x : Vec) (i : Fin 3) : (RedundantGridTable.encode (x i)).length ≤ (encode x).length :=
 VectorNormRadiusData.coordinate_length x i

theorem coordinate_bound (x : Vec) (i : Fin 3) : Bound (encode x).length (x i) := VectorNormRadiusData.coordinate_bound x i

theorem quotient_bound (x : Vec) : Bound (2*(encode x).length+1) (quotient x) := by
 have h:=div_bound (coordinate_bound x 1) (coordinate_bound x 0)
 convert h using 1 <;> first | rfl | omega

theorem plus_bound (x : Vec) : Bound (2*(encode x).length+4) (plus x) := by
 have h:=add_bound (quotient_bound x) (ofNat_bound (by decide : 1 ≤ 2^1))
 convert h using 1 <;> first | rfl | omega

theorem scaled_bound (x : Vec) : Bound (2*(encode x).length+8) (scaled x) := by
 have h:=mul_bound (ofNat_bound (by decide : 8 ≤ 2^3)) (plus_bound x)
 convert h using 1 <;> first | rfl | omega

theorem ratio_bound (x : Vec) : Bound (3*(encode x).length+9) (ratio x) := by
 have h:=div_bound (scaled_bound x) (coordinate_bound x 2)
 convert h using 1 <;> first | rfl | omega

theorem coordinate_length (x : Vec) (i : Fin 3) : (RedundantGridTable.encode (x i)).length ≤ width (encode x).length := by
 have h:=input_lengths x i
 unfold width
 omega

theorem quotient_length (x : Vec) : (RedundantGridTable.encode (quotient x)).length ≤ width (encode x).length := by
 have h:=RedundantGridTable.encode_length (quotient_bound x)
 unfold width
 omega

theorem plus_length (x : Vec) : (RedundantGridTable.encode (plus x)).length ≤ width (encode x).length := by
 have h:=RedundantGridTable.encode_length (plus_bound x)
 unfold width
 omega

theorem scaled_length (x : Vec) : (RedundantGridTable.encode (scaled x)).length ≤ width (encode x).length := by
 have h:=RedundantGridTable.encode_length (scaled_bound x)
 unfold width
 omega

theorem ratio_length (x : Vec) : (RedundantGridTable.encode (ratio x)).length ≤ width (encode x).length := by
 have h:=RedundantGridTable.encode_length (ratio_bound x)
 unfold width
 omega

theorem literal1_length (x : Vec) : (RedundantGridTable.encode (ofNat 1)).length ≤ width (encode x).length := by
 change 8 ≤ width (encode x).length
 unfold width
 omega

theorem literal8_length (x : Vec) : (RedundantGridTable.encode (ofNat 8)).length ≤ width (encode x).length := by
 change 14 ≤ width (encode x).length
 unfold width
 omega

theorem quotient_input_length (x : Vec) : (quotientInput x).length ≤ width (encode x).length := by
 simp only [quotientInput,encode,VectorNormRadiusData.encode,List.length_append,width]
 omega

theorem plus_input_length (x : Vec) : (plusInput x).length ≤ width (encode x).length := by
 have h:=RedundantGridTable.encode_length (quotient_bound x)
 have h1:(RedundantGridTable.encode (ofNat 1)).length=8:=rfl
 simp only [plusInput,List.length_append,h1,width]
 omega

theorem scaled_input_length (x : Vec) : (scaledInput x).length ≤ width (encode x).length := by
 have h:=RedundantGridTable.encode_length (plus_bound x)
 have h8:(RedundantGridTable.encode (ofNat 8)).length=14:=rfl
 simp only [scaledInput,List.length_append,h8,width]
 omega

theorem ratio_input_length (x : Vec) : (ratioInput x).length ≤ width (encode x).length := by
 have hs:=RedundantGridTable.encode_length (scaled_bound x)
 have hx:=input_lengths x 2
 simp only [ratioInput,List.length_append,width]
 omega

theorem output_length (x : Vec) : (output x).length ≤ width (encode x).length := ratio_length x

theorem target_length_bound (x : Vec) : target x ≤ (output x).length := ClogCeilData.target_le_length (ratio x)

theorem fuel_bound (x : Vec) : RationalFrameCoordinates.fuel (value (x 0)) (value (x 1)) (value (x 2)) ≤ width (encode x).length := by
 rw [←target_eq_fuel]
 exact (target_length_bound x).trans (output_length x)

theorem width_mono {m n : ℕ} (h:m ≤ n) : width m ≤ width n := by unfold width;omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FuelRatioData

import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormUpperResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.ScaledSqrt.SqrtBounds

/-! Exact redundant data for executed normalization and the stable chart.
All precision counts remain arbitrary. The original stored fields, total
division and dyadic endpoint representatives are retained without host rational
normalization. These are value and width bridges, not new machine contracts. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DirectionChartData
open VectorNormRadiusData Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def input (j : ℕ) (x : Vec) := VectorNormUpperResources.input j x
def upper (x : Vec) (j : ℕ) := VectorNormUpperResources.endpoint x j
def direction (x : Vec) (j : ℕ) (i : Fin 3) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (x i) (upper x j)
def directionOutput (j : ℕ) (x : Vec) := natBits j++encode (direction x j)
def directionDivisionInput (x : Vec) (j : ℕ) (i : Fin 3) := RedundantGridTable.encode (x i)++RedundantGridTable.encode (upper x j)
def chartAbs (y : Vec) := absFrac (y 2)
def chartSum (y : Vec) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (chartAbs y)
def chartSquare (y : Vec) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) (chartSum y)
def chartEndpoint (y : Vec) (j : ℕ) := ScaledDyadicSqrtData.endpoint (chartSquare y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) j
def chartOutput (j : ℕ) (y : Vec) := RedundantGridTable.encode (chartEndpoint y j)
def chartAddInput (y : Vec) := RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)++RedundantGridTable.encode (chartAbs y)
def chartMulInput (y : Vec) := RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)++RedundantGridTable.encode (chartSum y)
def chartScaledInput (j : ℕ) (y : Vec) := ScaledDyadicSqrtData.input j (chartSquare y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)
def width (n j : ℕ) := 1000000*(1+n+j)

theorem upper_pos (x : Vec) (j : ℕ) : 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (upper x j) := VectorNormUpperResources.endpoint_pos x j

theorem direction_value (x : Vec) (j : ℕ) (i : Fin 3) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (direction x j i)=RationalFrameCoordinates.scaled (values x) (RationalFrameCoordinates.radius (values x)) j i := by
 rw [direction,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_div,upper,VectorNormUpperResources.endpoint_value]
 rfl

theorem upper_sq_bound (x : Vec) (j : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (norm x) ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (upper x j)^2 := by
 have h0:0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (norm x):=by
  rw [norm_value]
  exact RationalDirectionIntervals.rationalNormSq_nonneg _
 have h1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (norm x) ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (radius x)*Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (radius x):=by
  simpa only [pow_two] using norm_le_radius_sq x
 exact (ScaledDyadicSqrtData.endpoint_accuracy (norm x) (radius x) j (radius_pos x) h0 h1).2.2.1

theorem coordinate_sq_le_norm (x : Vec) (i : Fin 3) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)^2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (norm x) := by
 rw [norm_value]
 unfold RationalDirectionIntervals.rationalNormSq
 exact Finset.single_le_sum (fun k _=>sq_nonneg (values x k)) (Finset.mem_univ i)

theorem direction_abs_le_one (x : Vec) (j : ℕ) (i : Fin 3) : |Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (direction x j i)| ≤ 1 := by
 have hu:=upper_pos x j
 have hs:|Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)|^2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (upper x j)^2:=by
  simpa only [sq_abs] using (coordinate_sq_le_norm x i).trans (upper_sq_bound x j)
 have hxi:|Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)| ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (upper x j):=by nlinarith [abs_nonneg (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i))]
 rw [direction,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_div,abs_div,abs_of_pos hu]
 exact (div_le_one hu).2 hxi

theorem direction_nonneg_iff (x : Vec) (j : ℕ) (i : Fin 3) :
 0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (direction x j i) ↔ 0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i) := by
 rw [direction,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_div,le_div_iff₀ (upper_pos x j),zero_mul]

theorem direction_negative_iff (x : Vec) (j : ℕ) (i : Fin 3) :
 value (direction x j i)<0 ↔ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)<0 := by
 rw [direction,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_div,div_lt_iff₀ (upper_pos x j),zero_mul]

theorem direction_sign (x : Vec) (j : ℕ) (i : Fin 3) :
 RedundantOrder.negative (direction x j i)=RedundantOrder.negative (x i) := by
 simp only [RedundantOrder.negative_spec,direction_negative_iff]

theorem chartSquare_value (y : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (chartSquare y)=2*(1+|Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (y 2)|) := by
 simp only [chartSquare,chartSum,chartAbs,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_add,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,absFrac_value]
 norm_num

theorem chartEndpoint_value (y : Vec) (j : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (chartEndpoint y j)=
 (Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (2*(1+|Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (y 2)|)) 2 j).2.1 := by
 rw [chartEndpoint,ScaledDyadicSqrtData.endpoint_value,chartSquare_value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
 norm_num

theorem original_chart_value (x : Vec) (j : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (chartEndpoint (direction x j) j)=
 RationalFrameCoordinates.chartUpper (values x) (RationalFrameCoordinates.radius (values x)) j := by
 rw [chartEndpoint_value,direction_value]
 rfl

theorem chartSquare_range (x : Vec) (j : ℕ) :
 2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (chartSquare (direction x j)) ∧ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (chartSquare (direction x j)) ≤ 4 := by
 rw [chartSquare_value]
 have h:=direction_abs_le_one x j 2
 have h0:=abs_nonneg (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (direction x j 2))
 constructor <;> linarith

theorem chartEndpoint_pos (y : Vec) (j : ℕ) : 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (chartEndpoint y j) := by
 change 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) (DyadicSqrtColdUpper.endpoint (ScaledDyadicSqrtData.normalized (chartSquare y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)) j))
 rw [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
 exact mul_pos (by norm_num) (DyadicSqrtColdUpper.endpoint_pos _ j)

theorem chartEndpoint_accuracy (x : Vec) (j : ℕ) :
 0 ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (chartEndpoint (direction x j) j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (chartSquare (direction x j)):ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (chartEndpoint (direction x j) j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (chartSquare (direction x j)):ℝ) ≤ 2/(2:ℝ)^j := by
 have hq:=chartSquare_range x j
 have h:=ScaledDyadicSqrtData.endpoint_accuracy (chartSquare (direction x j)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) j
  (by norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]) (by linarith [hq.1]) (by norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat];linarith [hq.2])
 simpa only [chartEndpoint,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,
  Nat.cast_ofNat, Rat.cast_ofNat] using And.intro h.2.2.2.1 h.2.2.2.2

theorem input_lengths (j : ℕ) (x : Vec) :
 (natBits j).length ≤ (input j x).length ∧ (encode x).length ≤ (input j x).length :=
 VectorNormUpperResources.input_lengths j x

theorem coordinate_bound (j : ℕ) (x : Vec) (i : Fin 3) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (input j x).length (x i) :=
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (VectorNormRadiusData.coordinate_bound x i) (input_lengths j x).2

theorem upper_bound (j : ℕ) (x : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (3*(input j x).length+j+9) (upper x j) := by
 have hr:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (3*(input j x).length+7) (radius x):=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (VectorNormRadiusData.radius_bound x) (by have h:=(input_lengths j x).2;omega)
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hr (ScaledDyadicSqrtData.unitEndpoint_bound (norm x) (radius x) j)
 convert h using 1 <;> first | rfl | omega

theorem direction_bound (j : ℕ) (x : Vec) (i : Fin 3) :
 Bound (4*(input j x).length+j+10) (direction x j i) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div_bound (coordinate_bound j x i) (upper_bound j x)
 convert h using 1 <;> first | rfl | omega

theorem upper_length (j : ℕ) (x : Vec) :
 (RedundantGridTable.encode (upper x j)).length ≤ width (input j x).length j := by
 have h:=RedundantGridTable.encode_length (upper_bound j x)
 unfold width
 omega

theorem direction_length (j : ℕ) (x : Vec) (i : Fin 3) :
 (RedundantGridTable.encode (direction x j i)).length ≤ width (input j x).length j := by
 have h:=RedundantGridTable.encode_length (direction_bound j x i)
 unfold width
 omega

theorem direction_division_input_length (j : ℕ) (x : Vec) (i : Fin 3) :
 (directionDivisionInput x j i).length ≤ width (input j x).length j := by
 have hx:=(VectorNormRadiusData.coordinate_length x i).trans (input_lengths j x).2
 have hu:=RedundantGridTable.encode_length (upper_bound j x)
 simp only [directionDivisionInput,List.length_append,width]
 omega

theorem direction_output_length (j : ℕ) (x : Vec) :
 (directionOutput j x).length ≤ width (input j x).length j := by
 have h0:=RedundantGridTable.encode_length (direction_bound j x 0)
 have h1:=RedundantGridTable.encode_length (direction_bound j x 1)
 have h2:=RedundantGridTable.encode_length (direction_bound j x 2)
 have hj:=(input_lengths j x).1
 simp only [directionOutput,encode,List.length_append,width]
 omega

theorem chartAbs_bound (j : ℕ) (y : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (input j y).length (chartAbs y) :=
 absFrac_bound (coordinate_bound j y 2)

theorem chartSum_bound (j : ℕ) (y : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound ((input j y).length+3) (chartSum y) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (by decide : 1 ≤ 2^1)) (chartAbs_bound j y)
 convert h using 1 <;> first | rfl | omega

theorem chartSquare_bound (j : ℕ) (y : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound ((input j y).length+6) (chartSquare y) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (by decide : 2 ≤ 2^2)) (chartSum_bound j y)
 convert h using 1 <;> first | rfl | omega

theorem chartEndpoint_bound (y : Vec) (j : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (j+4) (chartEndpoint y j) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (by decide : 2 ≤ 2^2))
  (ScaledDyadicSqrtData.unitEndpoint_bound (chartSquare y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) j)
 convert h using 1 <;> first | rfl | omega

theorem chart_abs_length (j : ℕ) (y : Vec) :
 (RedundantGridTable.encode (chartAbs y)).length ≤ width (input j y).length 0 := by
 have h:=RedundantGridTable.encode_length (chartAbs_bound j y)
 unfold width
 omega

theorem chart_sum_length (j : ℕ) (y : Vec) :
 (RedundantGridTable.encode (chartSum y)).length ≤ width (input j y).length 0 := by
 have h:=RedundantGridTable.encode_length (chartSum_bound j y)
 unfold width
 omega

theorem chart_square_length (j : ℕ) (y : Vec) :
 (RedundantGridTable.encode (chartSquare y)).length ≤ width (input j y).length 0 := by
 have h:=RedundantGridTable.encode_length (chartSquare_bound j y)
 unfold width
 omega

theorem chart_add_input_length (j : ℕ) (y : Vec) :
 (chartAddInput y).length ≤ width (input j y).length 0 := by
 have h:=RedundantGridTable.encode_length (chartAbs_bound j y)
 have h1:(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)).length=8:=rfl
 simp only [chartAddInput,List.length_append,h1,width]
 omega

theorem chart_mul_input_length (j : ℕ) (y : Vec) :
 (chartMulInput y).length ≤ width (input j y).length 0 := by
 have h:=RedundantGridTable.encode_length (chartSum_bound j y)
 have h2:(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).length=10:=rfl
 simp only [chartMulInput,List.length_append,h2,width]
 omega

theorem chart_scaled_input_length (j : ℕ) (y : Vec) :
 (chartScaledInput j y).length ≤ width (input j y).length 0 := by
 have h:=RedundantGridTable.encode_length (chartSquare_bound j y)
 have hj:=(input_lengths j y).1
 have h2:(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).length=10:=rfl
 simp only [chartScaledInput,ScaledDyadicSqrtData.input,List.length_append,h2,width]
 omega

theorem chart_output_length (j : ℕ) (y : Vec) :
 (chartOutput j y).length ≤ width (input j y).length j := by
 have h:=RedundantGridTable.encode_length (chartEndpoint_bound y j)
 unfold chartOutput width
 omega

theorem width_mono {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) : width m i ≤ width n j := by unfold width;omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DirectionChartData

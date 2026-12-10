import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DirectionChartData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CandidateMatrixData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Original executed spinor-frame data routed through the actual candidate
assembly layout [a,b;-conj b,conj a]. The north chart therefore stores -r0 in
the real part of b; the south chart stores -r1 in a and -major in b. All
representatives remain redundant. This is a semantic and width bridge only. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameMatrixData
open VectorNormRadiusData Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def input (j : ℕ) (y : Vec) := DirectionChartData.input j y
def D (j : ℕ) (y : Vec) := DirectionChartData.chartEndpoint y j
def r0 (j : ℕ) (y : Vec) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (y 0) (D j y)
def r1 (j : ℕ) (y : Vec) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (y 1) (D j y)
def major (j : ℕ) (y : Vec) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (D j y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)
def south (y : Vec) := RedundantOrder.negative (y 2)
def parts (r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) : CandidateMatrixData.Parts :=
 if b then
  fun | 0=>r0 | 1=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg r1 | 2=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg major | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0
 else
  fun | 0=>major | 1=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0 | 2=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg r0 | _=>r1
def frameParts (j : ℕ) (y : Vec) := parts (r0 j y) (r1 j y) (major j y) (south y)
def encode (j : ℕ) (y : Vec) := CandidateMatrixData.encodeParts (frameParts j y)
def matrixOfParts (f : CandidateMatrixData.Parts) (u v : Fin 2) : RedundantCayley.Gaussian :=
 let a:RedundantCayley.Gaussian:=(f 0,f 1)
 let b:RedundantCayley.Gaussian:=(f 2,f 3)
 if u=0 then (if v=0 then a else b)
 else if v=0 then RedundantGridTable.negate (RedundantGridTable.conj b)
 else RedundantGridTable.conj a
def divisionLeft (j : ℕ) (y : Vec) : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac | 0=>y 0 | 1=>y 1 | _=>D j y
def divisionRight (j : ℕ) (y : Vec) : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac | 0=>D j y | 1=>D j y | _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2
def quotient (j : ℕ) (y : Vec) : Fin 3→Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac | 0=>r0 j y | 1=>r1 j y | _=>major j y
def partBound (n j : ℕ) := n+j+8
abbrev width := DirectionChartData.width

theorem encodeParts_eq_entries (f : CandidateMatrixData.Parts) : CandidateMatrixData.encodeParts f=
 GaussianCodec.encode (matrixOfParts f 0 0)++GaussianCodec.encode (matrixOfParts f 0 1)++
 GaussianCodec.encode (matrixOfParts f 1 0)++GaussianCodec.encode (matrixOfParts f 1 1) := by
 simp only [CandidateMatrixData.encodeParts,matrixOfParts,GaussianCodec.encode,
  RedundantGridTable.negate,RedundantGridTable.conj,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.neg,List.append_assoc]
 rfl

theorem encode_eq_entries (j : ℕ) (y : Vec) : encode j y=
 GaussianCodec.encode (matrixOfParts (frameParts j y) 0 0)++GaussianCodec.encode (matrixOfParts (frameParts j y) 0 1)++
 GaussianCodec.encode (matrixOfParts (frameParts j y) 1 0)++GaussianCodec.encode (matrixOfParts (frameParts j y) 1 1) :=
 encodeParts_eq_entries (frameParts j y)

theorem quotient_eq_div (j : ℕ) (y : Vec) (i : Fin 3) :
 quotient j y i=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (divisionLeft j y i) (divisionRight j y i) := by fin_cases i <;> rfl

/-- Every one of the four interpreted entries equals the original executed
frame, at every count. No fuel, nonzero-vector or extra chart flag is supplied. -/
theorem valueMatrix (j : ℕ) (x : Vec) (u v : Fin 2) :
 RedundantCayley.values (matrixOfParts (frameParts j (DirectionChartData.direction x j)) u v)=
 RationalFrameCoordinates.frameData (values x) (RationalFrameCoordinates.radius (values x)) j u v := by
 have h0:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (r0 j (DirectionChartData.direction x j))=
  RationalFrameCoordinates.scaled (values x) (RationalFrameCoordinates.radius (values x)) j 0 /
  RationalFrameCoordinates.chartUpper (values x) (RationalFrameCoordinates.radius (values x)) j := by
  simp only [r0,D,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_div,DirectionChartData.direction_value,DirectionChartData.original_chart_value]
 have h1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (r1 j (DirectionChartData.direction x j))=
  RationalFrameCoordinates.scaled (values x) (RationalFrameCoordinates.radius (values x)) j 1 /
  RationalFrameCoordinates.chartUpper (values x) (RationalFrameCoordinates.radius (values x)) j := by
  simp only [r1,D,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_div,DirectionChartData.direction_value,DirectionChartData.original_chart_value]
 have hm:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (major j (DirectionChartData.direction x j))=
  RationalFrameCoordinates.chartUpper (values x) (RationalFrameCoordinates.radius (values x)) j/2 := by
  simp only [major,D,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_div,DirectionChartData.original_chart_value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
  norm_num
 by_cases hx:0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x 2)
 · have hs:south (DirectionChartData.direction x j)=false:=by
    rw [south,DirectionChartData.direction_sign,RedundantOrder.negative_spec]
    simp only [decide_eq_false_iff_not,not_lt]
    exact hx
   fin_cases u <;> fin_cases v <;>
    simp [frameParts,parts,hs,matrixOfParts,RedundantGridTable.negate,RedundantGridTable.conj,
     RedundantCayley.values,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,h0,h1,hm,RationalFrameCoordinates.frameData,
     RationalFrameCoordinates.spinorData,values,hx,PellGridTable.conjPair,Prod.neg_mk]
 · have hs:south (DirectionChartData.direction x j)=true:=by
    rw [south,DirectionChartData.direction_sign,RedundantOrder.negative_spec]
    simp only [decide_eq_true_eq]
    exact lt_of_not_ge hx
   fin_cases u <;> fin_cases v <;>
    simp [frameParts,parts,hs,matrixOfParts,RedundantGridTable.negate,RedundantGridTable.conj,
     RedundantCayley.values,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,h0,h1,hm,RationalFrameCoordinates.frameData,
     RationalFrameCoordinates.spinorData,values,hx,PellGridTable.conjPair,Prod.neg_mk]

theorem input_lengths (j : ℕ) (y : Vec) :
 (natBits j).length ≤ (input j y).length ∧ (VectorNormRadiusData.encode y).length ≤ (input j y).length :=
 DirectionChartData.input_lengths j y

theorem D_bound (j : ℕ) (y : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (j+4) (D j y) := DirectionChartData.chartEndpoint_bound y j

theorem r0_bound (j : ℕ) (y : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound ((input j y).length+j+5) (r0 j y) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div_bound (DirectionChartData.coordinate_bound j y 0) (D_bound j y)
 convert h using 1 <;> first | rfl | (dsimp only [input]; omega)

theorem r1_bound (j : ℕ) (y : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound ((input j y).length+j+5) (r1 j y) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div_bound (DirectionChartData.coordinate_bound j y 1) (D_bound j y)
 convert h using 1 <;> first | rfl | (dsimp only [input]; omega)

theorem major_bound (j : ℕ) (y : Vec) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (j+7) (major j y) := by
 have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div_bound (D_bound j y) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (by decide : 2 ≤ 2^2))
 convert h using 1 <;> first | rfl | (dsimp only [input]; omega)

theorem parts_bound_from {b : ℕ} {r0 r1 major : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (h0:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b r0) (h1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b r1) (hm:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b major)
 (sign : Bool) (i : Fin 4) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b (parts r0 r1 major sign i) := by
 have hz:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0):=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat_bound (Nat.zero_le _)
 cases sign <;> fin_cases i <;> simp only [parts,Bool.false_eq_true,↓reduceIte]
 · exact hm
 · exact hz
 · exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound h0
 · exact h1
 · exact h0
 · exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound h1
 · exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound hm
 · exact hz

theorem quotient_bound (j : ℕ) (y : Vec) (i : Fin 3) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (partBound (input j y).length j) (quotient j y i) := by
 fin_cases i
 · exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (r0_bound j y) (by unfold partBound;omega)
 · exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (r1_bound j y) (by unfold partBound;omega)
 · exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (major_bound j y) (by unfold partBound;omega)

theorem parts_bound (j : ℕ) (y : Vec) (i : Fin 4) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (partBound (input j y).length j) (frameParts j y i) :=
 parts_bound_from (quotient_bound j y 0) (quotient_bound j y 1) (quotient_bound j y 2) (south y) i

theorem negative_bound (j : ℕ) (y : Vec) (i : Fin 3) :
 Bound (partBound (input j y).length j) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (quotient j y i)) := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound (quotient_bound j y i)

theorem D_length (j : ℕ) (y : Vec) : (RedundantGridTable.encode (D j y)).length ≤ width (input j y).length j :=
 DirectionChartData.chart_output_length j y

theorem r0_length (j : ℕ) (y : Vec) : (RedundantGridTable.encode (r0 j y)).length ≤ width (input j y).length j := by
 have h:=RedundantGridTable.encode_length (r0_bound j y)
 unfold width DirectionChartData.width
 omega

theorem r1_length (j : ℕ) (y : Vec) : (RedundantGridTable.encode (r1 j y)).length ≤ width (input j y).length j := by
 have h:=RedundantGridTable.encode_length (r1_bound j y)
 unfold width DirectionChartData.width
 omega

theorem major_length (j : ℕ) (y : Vec) : (RedundantGridTable.encode (major j y)).length ≤ width (input j y).length j := by
 have h:=RedundantGridTable.encode_length (major_bound j y)
 unfold width DirectionChartData.width
 omega

theorem division_input_length (j : ℕ) (y : Vec) (i : Fin 3) :
 (RedundantGridTable.encode (divisionLeft j y i)++RedundantGridTable.encode (divisionRight j y i)).length ≤
 width (input j y).length j := by
 have h0:=(VectorNormRadiusData.coordinate_length y 0).trans (input_lengths j y).2
 have h1:=(VectorNormRadiusData.coordinate_length y 1).trans (input_lengths j y).2
 have hd:=RedundantGridTable.encode_length (D_bound j y)
 have h2:(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2)).length=10:=rfl
 fin_cases i <;> simp [divisionLeft,divisionRight,List.length_append,h2,width,DirectionChartData.width]
 all_goals omega

theorem encode_length (j : ℕ) (y : Vec) : (encode j y).length ≤ width (input j y).length j := by
 have h:=CandidateMatrixData.encodeParts_length (parts_bound j y)
 unfold encode width DirectionChartData.width partBound at *
 omega

theorem partBound_mono {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) : partBound m i ≤ partBound n j := by unfold partBound;omega
theorem width_mono {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) : width m i ≤ width n j := DirectionChartData.width_mono hm hi

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameMatrixData

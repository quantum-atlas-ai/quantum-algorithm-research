import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameMatrixData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
namespace QuantumAlgorithmResearchTests.FrameMatrixDataRegression
open VectorNormRadiusData

-- All four entries of the assembly ABI equal the original frame for every
-- count, with the chart selected by the original coordinate's preserved sign.
example (j : ℕ) (x : Vec) :
 (fun u v=>RedundantCayley.values (FrameMatrixData.matrixOfParts
  (FrameMatrixData.frameParts j (DirectionChartData.direction x j)) u v))=
 RationalFrameCoordinates.frameData (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)) (RationalFrameCoordinates.radius (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i))) j := by
 funext u v
 exact FrameMatrixData.valueMatrix j x u v

example (q0 q1 qm : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : CandidateMatrixData.encodeParts (FrameMatrixData.parts q0 q1 qm false)=
 RedundantGridTable.encode qm++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)++
 RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg q0)++RedundantGridTable.encode q1++
 RedundantGridTable.encode q0++RedundantGridTable.encode q1++
 RedundantGridTable.encode qm++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0) := rfl
example (q0 q1 qm : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : CandidateMatrixData.encodeParts (FrameMatrixData.parts q0 q1 qm true)=
 RedundantGridTable.encode q0++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg q1)++
 RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg qm)++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)++
 RedundantGridTable.encode qm++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0)++
 RedundantGridTable.encode q0++RedundantGridTable.encode q1 := rfl

-- North: [major, -r0+i*r1; r0+i*r1, major]. This specifically detects the
-- incorrect tempting choice of +r0 in assembly's b-real field.
example (q0 q1 qm : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (u v : Fin 2) :
 RedundantCayley.values (FrameMatrixData.matrixOfParts (FrameMatrixData.parts q0 q1 qm false) u v)=
 if u=0 then (if v=0 then (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value qm,0) else (-Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q0,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q1))
 else if v=0 then (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q0,value q1) else (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value qm,0) := by
 fin_cases u <;> fin_cases v <;>
  norm_num [FrameMatrixData.matrixOfParts,FrameMatrixData.parts,RedundantGridTable.negate,
   RedundantGridTable.conj,RedundantCayley.values,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]

-- South: [r0-i*r1, -major; major, r0+i*r1]. Both off-diagonal locations
-- and the south r1 sign are independently visible.
example (q0 q1 qm : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (u v : Fin 2) :
 RedundantCayley.values (FrameMatrixData.matrixOfParts (FrameMatrixData.parts q0 q1 qm true) u v)=
 if u=0 then (if v=0 then (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q0,-Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q1) else (-Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value qm,0))
 else if v=0 then (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value qm,0) else (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q0,value q1) := by
 fin_cases u <;> fin_cases v <;>
  norm_num [FrameMatrixData.matrixOfParts,FrameMatrixData.parts,RedundantGridTable.negate,
   RedundantGridTable.conj,RedundantCayley.values,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_neg,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]

example (j : ℕ) (y : Vec) : FrameMatrixData.encode j y=
 GaussianCodec.encode (FrameMatrixData.matrixOfParts (FrameMatrixData.frameParts j y) 0 0)++
 GaussianCodec.encode (FrameMatrixData.matrixOfParts (FrameMatrixData.frameParts j y) 0 1)++
 GaussianCodec.encode (FrameMatrixData.matrixOfParts (FrameMatrixData.frameParts j y) 1 0)++
 GaussianCodec.encode (FrameMatrixData.matrixOfParts (FrameMatrixData.frameParts j y) 1 1) :=
 FrameMatrixData.encode_eq_entries j y

example {b : ℕ} {q0 q1 qm : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (h0:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b q0) (h1:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b q1) (hm:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b qm) (sign : Bool) (i : Fin 4) :
 Bound b (FrameMatrixData.parts q0 q1 qm sign i) := FrameMatrixData.parts_bound_from h0 h1 hm sign i
example (j : ℕ) (y : Vec) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (j+4) (FrameMatrixData.D j y) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound ((FrameMatrixData.input j y).length+j+5) (FrameMatrixData.r0 j y) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound ((FrameMatrixData.input j y).length+j+5) (FrameMatrixData.r1 j y) ∧
 Bound (j+7) (FrameMatrixData.major j y) :=
 ⟨FrameMatrixData.D_bound j y,FrameMatrixData.r0_bound j y,FrameMatrixData.r1_bound j y,FrameMatrixData.major_bound j y⟩
example (j : ℕ) (y : Vec) (i : Fin 3) :
 FrameMatrixData.quotient j y i=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (FrameMatrixData.divisionLeft j y i) (FrameMatrixData.divisionRight j y i) :=
 FrameMatrixData.quotient_eq_div j y i
example (j : ℕ) (y : Vec) (i : Fin 3) :
 (RedundantGridTable.encode (FrameMatrixData.divisionLeft j y i)++RedundantGridTable.encode (FrameMatrixData.divisionRight j y i)).length ≤
 FrameMatrixData.width (FrameMatrixData.input j y).length j := FrameMatrixData.division_input_length j y i
example (j : ℕ) (y : Vec) : (FrameMatrixData.encode j y).length ≤
 FrameMatrixData.width (FrameMatrixData.input j y).length j := FrameMatrixData.encode_length j y
example {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 FrameMatrixData.partBound m i ≤ FrameMatrixData.partBound n j := FrameMatrixData.partBound_mono hm hi

def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(5,5),(2,7),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(6,0),(0,2),by decide⟩
def southVector : Vec | 0=>cancelled | 1=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2 | _=>negativeDen
def northVector : Vec := fun _=>cancelled
example (j : ℕ) : FrameMatrixData.frameParts j (DirectionChartData.direction southVector j) 1=
 neg (FrameMatrixData.r1 j (DirectionChartData.direction southVector j)) := by
 have hs:FrameMatrixData.south (DirectionChartData.direction southVector j)=true:=by
  rw [FrameMatrixData.south,DirectionChartData.direction_sign]
  decide
 simp only [FrameMatrixData.frameParts,FrameMatrixData.parts,hs,↓reduceIte]
example (j : ℕ) : FrameMatrixData.frameParts j (DirectionChartData.direction northVector j) 2=
 neg (FrameMatrixData.r0 j (DirectionChartData.direction northVector j)) := by
 have hs:FrameMatrixData.south (DirectionChartData.direction northVector j)=false:=by
  rw [FrameMatrixData.south,DirectionChartData.direction_sign]
  decide
 simp only [FrameMatrixData.frameParts,FrameMatrixData.parts,hs,Bool.false_eq_true,↓reduceIte]
example : FrameMatrixData.input 0 northVector=natBits 0++VectorNormRadiusData.encode northVector := rfl

end QuantumAlgorithmResearchTests.FrameMatrixDataRegression

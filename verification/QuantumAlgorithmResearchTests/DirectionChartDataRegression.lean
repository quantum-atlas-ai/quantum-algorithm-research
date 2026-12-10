import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DirectionChartData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
namespace QuantumAlgorithmResearchTests.DirectionChartDataRegression
open VectorNormRadiusData

-- Every original count is allowed; no preselected fuel or supplied upper norm.
example (x : Vec) (j : ℕ) (i : Fin 3) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.direction x j i)=
 RationalFrameCoordinates.scaled (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)) (RationalFrameCoordinates.radius (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i))) j i :=
 DirectionChartData.direction_value x j i
example (x : Vec) (j : ℕ) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.chartEndpoint (DirectionChartData.direction x j) j)=
 RationalFrameCoordinates.chartUpper (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)) (RationalFrameCoordinates.radius (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i))) j :=
 DirectionChartData.original_chart_value x j
example (x : Vec) (j : ℕ) (i : Fin 3) :
 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.upper x j) ∧ |Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.direction x j i)| ≤ 1 ∧
 (0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.direction x j i) ↔ 0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (x i)) ∧
 RedundantOrder.negative (DirectionChartData.direction x j i)=RedundantOrder.negative (x i) :=
 ⟨DirectionChartData.upper_pos x j,DirectionChartData.direction_abs_le_one x j i,
  DirectionChartData.direction_nonneg_iff x j i,DirectionChartData.direction_sign x j i⟩
example (x : Vec) (j : ℕ) :
 2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.chartSquare (DirectionChartData.direction x j)) ∧
 value (DirectionChartData.chartSquare (DirectionChartData.direction x j)) ≤ 4 :=
 DirectionChartData.chartSquare_range x j
example (x : Vec) (j : ℕ) :
 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.chartEndpoint (DirectionChartData.direction x j) j) ∧
 0 ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.chartEndpoint (DirectionChartData.direction x j) j):ℝ)-
  Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.chartSquare (DirectionChartData.direction x j)):ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.chartEndpoint (DirectionChartData.direction x j) j):ℝ)-
  Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.chartSquare (DirectionChartData.direction x j)):ℝ) ≤ 2/(2:ℝ)^j :=
 ⟨DirectionChartData.chartEndpoint_pos _ j,DirectionChartData.chartEndpoint_accuracy x j⟩

example (x : Vec) (j : ℕ) : DirectionChartData.directionOutput j x=
 natBits j++VectorNormRadiusData.encode (fun i=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (x i) (VectorNormUpperResources.endpoint x j)) := rfl
example (y : Vec) (j : ℕ) : DirectionChartData.chartOutput j y=
 RedundantGridTable.encode (ScaledDyadicSqrtData.endpoint
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (VectorNormRadiusData.absFrac (y 2)))) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 2) j) := rfl

-- Bounds refer to stored fields and the sole thirteen-field input length.
example (x : Vec) (j : ℕ) (i : Fin 3) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (3*(DirectionChartData.input j x).length+j+9) (DirectionChartData.upper x j) ∧
 Bound (4*(DirectionChartData.input j x).length+j+10) (DirectionChartData.direction x j i) :=
 ⟨DirectionChartData.upper_bound j x,DirectionChartData.direction_bound j x i⟩
example (x : Vec) (j : ℕ) (i : Fin 3) :
 (DirectionChartData.directionDivisionInput x j i).length ≤ DirectionChartData.width (DirectionChartData.input j x).length j ∧
 (DirectionChartData.directionOutput j x).length ≤ DirectionChartData.width (DirectionChartData.input j x).length j :=
 ⟨DirectionChartData.direction_division_input_length j x i,DirectionChartData.direction_output_length j x⟩
example (y : Vec) (j : ℕ) :
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound (DirectionChartData.input j y).length (DirectionChartData.chartAbs y) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound ((DirectionChartData.input j y).length+3) (DirectionChartData.chartSum y) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound ((DirectionChartData.input j y).length+6) (DirectionChartData.chartSquare y) ∧
 Bound (j+4) (DirectionChartData.chartEndpoint y j) :=
 ⟨DirectionChartData.chartAbs_bound j y,DirectionChartData.chartSum_bound j y,
  DirectionChartData.chartSquare_bound j y,DirectionChartData.chartEndpoint_bound y j⟩
example (y : Vec) (j : ℕ) :
 (DirectionChartData.chartAddInput y).length ≤ DirectionChartData.width (DirectionChartData.input j y).length 0 ∧
 (DirectionChartData.chartMulInput y).length ≤ DirectionChartData.width (DirectionChartData.input j y).length 0 ∧
 (DirectionChartData.chartScaledInput j y).length ≤ DirectionChartData.width (DirectionChartData.input j y).length 0 ∧
 (DirectionChartData.chartOutput j y).length ≤ DirectionChartData.width (DirectionChartData.input j y).length j :=
 ⟨DirectionChartData.chart_add_input_length j y,DirectionChartData.chart_mul_input_length j y,
  DirectionChartData.chart_scaled_input_length j y,DirectionChartData.chart_output_length j y⟩

def zeroVector : Vec := fun _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 0
example (j : ℕ) (i : Fin 3) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.direction zeroVector j i)=0 := by
 simp [DirectionChartData.direction,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_div,zeroVector,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example (j : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.chartSquare (DirectionChartData.direction zeroVector j))=2 := by
 rw [DirectionChartData.chartSquare_value]
 simp [DirectionChartData.direction,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_div,zeroVector,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]

def cancelled : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(5,5),(2,7),by decide⟩
def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := ⟨(6,0),(0,2),by decide⟩
def signedVector : Vec
 | 0=>cancelled | 1=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt (-3) | _=>negativeDen
example (j : ℕ) : RedundantOrder.negative (DirectionChartData.direction signedVector j 2)=true := by
 rw [DirectionChartData.direction_sign]
 decide
example (j : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.direction signedVector j 0)=0 := by
 have h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (signedVector 0)=0:=by
  change Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value cancelled=0
  norm_num [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value,cancelled]
 rw [DirectionChartData.direction,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_div,h,zero_div]

-- The arbitrary-y data model is total, but the [2,4] accuracy premise above
-- is proved for the actually generated direction, not for arbitrary y.
def largeVector : Vec := fun _=>Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 10
example : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.chartSquare largeVector)=22 := by
 rw [DirectionChartData.chartSquare_value]
 norm_num [largeVector,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]
example (j : ℕ) : 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (DirectionChartData.chartEndpoint largeVector j) :=
 DirectionChartData.chartEndpoint_pos largeVector j

end QuantumAlgorithmResearchTests.DirectionChartDataRegression

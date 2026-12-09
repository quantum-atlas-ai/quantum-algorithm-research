import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameQuotientBounds
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open Turing

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
namespace QuantumAlgorithmResearchTests.FrameQuotientBoundsRegression

-- All actual source stages are paid, including count drain and chart simulation.
example (P : FrameQuotientBounds.Constants) (j : ℕ) (y : VectorNormRadiusData.Vec) :
 PaidFrameQuotients.budget j y
  (P.chartCoef*ChartUpperResources.sizeBudget P.chart (natBits j++VectorNormRadiusData.encode y).length j)
  (P.sign*(1+DirectionChartData.width (natBits j++VectorNormRadiusData.encode y).length j)^2)
  (fun _=>P.division*(1+2*DirectionChartData.width (natBits j++VectorNormRadiusData.encode y).length j)^3) ≤
 FrameQuotientBounds.sourceSize P (natBits j++VectorNormRadiusData.encode y).length j :=
 FrameQuotientBounds.source_budget_bound P j y

example (P : FrameQuotientBounds.Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 FrameQuotientBounds.sourceSize P m i ≤ FrameQuotientBounds.sourceSize P n j :=
 FrameQuotientBounds.sourceSize_mono P hm hi

example (j : ℕ) (y : VectorNormRadiusData.Vec) (i : Fin 3) :
 (RedundantGridTable.encode (FrameMatrixData.divisionLeft j y i)++
  RedundantGridTable.encode (FrameMatrixData.divisionRight j y i)).length ≤
 DirectionChartData.width (natBits j++VectorNormRadiusData.encode y).length j :=
 FrameMatrixData.division_input_length j y i

example (j : ℕ) (y : VectorNormRadiusData.Vec) :
 (RedundantGridTable.encode (FrameMatrixData.D j y)).length ≤
 DirectionChartData.width (natBits j++VectorNormRadiusData.encode y).length j :=
 FrameMatrixData.D_length j y

end QuantumAlgorithmResearchTests.FrameQuotientBoundsRegression

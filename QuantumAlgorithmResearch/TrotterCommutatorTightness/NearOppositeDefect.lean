import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeLeading
import Mathlib.Analysis.Calculus.Deriv.Slope
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! The normalized defect of the actual matrix word, including the ideal
coefficient and its punctured slope in the same L2 operator norm. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki TrotterConnectedIsingResearch Filter Topology
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator

-- Derivative statements use the same L2 operator topology as their norm estimates.
local instance localMatrixAddCommGroup : AddCommGroup LocalMatrix :=
  Matrix.instL2OpNormedAddCommGroup.toAddCommGroup
local instance localMatrixModule : Module ℝ LocalMatrix :=
  (NormedSpace.complexToReal (E := LocalMatrix)).toModule
local instance localMatrixTopology : TopologicalSpace LocalMatrix :=
  Matrix.instL2OpNormedAddCommGroup.toUniformSpace.toTopologicalSpace

theorem near_sum (ε : ℝ) : nearA ε + nearB ε = ε • axisY := by
  rw [nearA_eq,nearB_eq]
  module

def normalizedDefect (k : ℕ) (ε : ℝ) : LocalMatrix :=
  suzukiSeries (recursiveSuzukiGenerators [nearA ε,nearB ε] k) (2*k+3) -
    (((2*k+3).factorial : ℝ)⁻¹) • (nearA ε+nearB ε)^(2*k+3)

theorem ideal_coefficient_hasDerivAt (n : ℕ) (hn : 2 ≤ n) :
    HasDerivAt (fun ε : ℝ => ((n.factorial : ℝ)⁻¹) • (nearA ε+nearB ε)^n) 0 0 := by
  have h : HasDerivAt (fun ε : ℝ => ε^n) 0 0 := by
    simpa [show n-1 ≠ 0 by omega] using hasDerivAt_pow n (0 : ℝ)
  have hd := (h.smul_const (axisY^n)).fun_const_smul ((n.factorial : ℝ)⁻¹)
  simpa only [localMatrixAddCommGroup,localMatrixModule,localMatrixTopology,
    near_sum,smul_pow,smul_zero,zero_smul] using hd

theorem normalizedDefect_hasDerivAt (k : ℕ) :
    HasDerivAt (normalizedDefect k) ((-leadingConstant k) • axisY) 0 := by
  unfold normalizedDefect
  simpa only [localMatrixAddCommGroup,localMatrixModule,localMatrixTopology,
    sub_zero] using
    (actual_leading_coefficient_hasDerivAt k).fun_sub
      (ideal_coefficient_hasDerivAt (2*k+3) (by omega))

theorem normalizedDefect_zero (k : ℕ) : normalizedDefect k 0 = 0 := by
  have h := congrArg (PowerSeries.coeff (2*k+3)) (nearDualWord_fst k)
  rw [coeff_fstSeries,nearDualWord,tangent_coefficient_fst] at h
  have he : (tangentSuzuki [tangentA,tangentB] k).map TrivSqZeroExt.fst =
      recursiveSuzukiGenerators [nearA 0,nearB 0] k := by
    simpa only [tangentEval_zero,List.map_cons,List.map_nil,nearA,nearB] using
      tangentSuzuki_eval [tangentA,tangentB] k 0
  rw [he] at h
  simp only [PowerSeries.coeff_one,show 2*k+3 ≠ 0 by omega,↓reduceIte] at h
  simp [normalizedDefect,h,near_sum]

theorem normalizedDefect_slope_norm (k : ℕ) :
    Tendsto (fun ε : ℝ => ‖ε⁻¹ • normalizedDefect k ε‖) (𝓝[≠] 0)
      (𝓝 (leadingConstant k)) := by
  have h := (normalizedDefect_hasDerivAt k).tendsto_slope_zero.norm
  simpa only [zero_add,normalizedDefect_zero,sub_zero,leading_derivative_norm] using h

#print axioms near_sum
#print axioms ideal_coefficient_hasDerivAt
#print axioms normalizedDefect_hasDerivAt
#print axioms normalizedDefect_zero
#print axioms normalizedDefect_slope_norm
end TrotterNearOppositeResearch

import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeGaussianAlphabet
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeControlledRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
open Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! A nonzero exact controlled-rotation parameter supplied by one actual
letter of the Gaussian alphabet. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix
open scoped Classical Matrix.Norms.L2Operator

def gaussianExactAngle : ℝ := 4*Real.arctan (4/3)

theorem gaussianExactAngle_pos : 0 < gaussianExactAngle := by
  exact mul_pos (by norm_num) (Real.arctan_pos.mpr (by norm_num))

theorem gaussianUY_rotationY : gaussianUY=rotationY (2*Real.arctan (4/3)) := by
  have hs : Real.sqrt (1+(4/3 : ℝ)^2)=5/3 := by
    rw [show 1+(4/3 : ℝ)^2=(5/3 : ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [rotationY_eq_trig,show (2*Real.arctan (4/3))/2=Real.arctan (4/3) by ring]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gaussianUY,Real.sin_arctan,Real.cos_arctan,hs]

theorem gaussianWordMatrix_singleton_UY :
    gaussianWordMatrix [1]=rotationY (gaussianExactAngle/2) := by
  rw [gaussianWordMatrix_cons,gaussianWordMatrix_nil,one_mul]
  change gaussianUY=rotationY (gaussianExactAngle/2)
  rw [show gaussianExactAngle/2=2*Real.arctan (4/3) by unfold gaussianExactAngle; ring]
  exact gaussianUY_rotationY

#print axioms gaussianExactAngle
#print axioms gaussianExactAngle_pos
#print axioms gaussianUY_rotationY
#print axioms gaussianWordMatrix_singleton_UY
end TrotterLongRangeResearch

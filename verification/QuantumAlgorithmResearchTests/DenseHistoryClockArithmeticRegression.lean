import QuantumAlgorithmResearch.DenseHistory.ClockThresholdArithmetic
import QuantumAlgorithmResearch.DenseHistory.ClockThresholdClip
import QuantumAlgorithmResearch.DenseHistory.ClockComputedWeight
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Strict consumers of the arithmetic and actual computed comparison corner.
The original-integral to completed AE readout bridge remains outside this batch. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
open scoped BigOperators

namespace QuantumAlgorithmResearchTests.DenseHistoryClockArithmeticRegression

example : Clock.thresholdWeight 3 1 = 3/4 := by
  norm_num [Clock.thresholdWeight,Clock.weightThreshold]
example : Clock.thresholdWeight 3 (-1) = -1 := by
  norm_num [Clock.thresholdWeight,Clock.weightThreshold]
example : Clock.thresholdWeight 3 0 = 0 := by
  norm_num [Clock.thresholdWeight,Clock.weightThreshold]
example : Clock.thresholdWeight 0 1 = -1 := by
  norm_num [Clock.thresholdWeight,Clock.weightThreshold]

example : Clock.integerSincPowerCoefficients 1 2 = [36,-12,1] := by
  norm_num [Clock.integerSincPowerCoefficients,Clock.integerSincCoefficient,Clock.sincFactorial,
    List.ofFn_succ,Finset.sum_range_succ]

example (j : Fin 4) :
    (Clock.clockIntegerNumerator 4 1 1 j.val:ℚ)/(Clock.clockIntegerDenominator 4 1 1:ℚ) =
      Clock.rationalPolynomialWeight 4 1 1 j := Clock.clockIntegerNumerator_ratio 4 1 1 (by decide) j

example (n : ℕ) (cs : List ℤ) (x : Reg n) :
    Clock.clockHornerValue n cs x = Clock.integerHorner cs
      ((4*(booleanWordLSBValue n x:ℤ)+2-2*(2^n:ℕ))^2) := Clock.clock_horner_value n cs x

example (n m d bits : ℕ) (primitive : Bool) (x : Reg n) :
    let cs := Clock.clockIntegerCoefficients (2^n) m d
    let E := Clock.clockIntegerDenominator (2^n) m d
    Clock.clockThresholdArithmeticValue n cs E bits primitive x =
      ((2:ℤ)^bits*((Clock.clockThresholdModelDenominator n E primitive:ℤ)+
        Clock.clockThresholdModelNumerator n cs primitive (booleanWordLSBValue n x)))/
          (2*(Clock.clockThresholdModelDenominator n E primitive:ℤ)) :=
  Clock.clock_threshold_arithmetic_value n _ _ bits primitive x

example (U bits : ℕ) (hb : bits < U) (a : Reg U) (ha : booleanWordLSBValue U a ≤ 2^bits) :
    (bitVecEquiv bits (fun j => a ⟨(Fin.rev j).val,by have := (Fin.rev j).isLt; omega⟩ ^^
      a ⟨bits,hb⟩)).val = min (2^bits-1) (booleanWordLSBValue U a) :=
  Clock.clock_clip_word_value U bits hb a ha

example (n U bits : ℕ) (p : BooleanDAGWord n (U+1)) (hb : bits < U) (x : Reg n)
    (ha : booleanWordLSBValue U (fun j => booleanDAGValue p.graph x (p.output j.castSucc)) ≤ 2^bits) :
    (bitVecEquiv bits (fun j => booleanDAGValue (Clock.clockThresholdClip p bits hb).graph x
      ((Clock.clockThresholdClip p bits hb).output j))).val =
        min (2^bits-1) (booleanWordLSBValue U (fun j => booleanDAGValue p.graph x (p.output j.castSucc))) :=
  Clock.clock_threshold_clip_value p bits hb x ha

open QuantumAlgorithmResearch.RitzQuantumAccess Matrix

example (n m d bits : ℕ) (hd : Odd d) (primitive : Bool) (x : Reg n) :
    Clock.clockWeightWord n m d bits primitive x =
      Clock.weightThresholdWord bits (if primitive then
        Clock.rationalPrimitiveWeight (2^n) m d (Clock.clockLabel n x)
      else Clock.rationalPolynomialWeight (2^n) m d (Clock.clockLabel n x)) :=
  Clock.clock_weight_word n m d bits hd primitive x

-- A nonconstant, signed primitive signal: the threshold is not a supplied input.
example (x y : Reg 3) :
    let p := Clock.clockWeightProgram 3 2 3 7 true
    ((q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) *
      q1ComputedMeanFrame p) x y =
      if x=y then (Clock.thresholdWeight 7 (Clock.rationalPrimitiveWeight 8 2 3
        (Clock.clockLabel 3 x)):ℂ) else 0 := by
  dsimp only
  rw [Clock.clock_weight_corner 3 2 3 7 (by decide) true]
  rfl

-- Actual emitted word at +1, including saturation and zero-bit precision.
example (n bits : ℕ) (x : Reg n) :
    (bitVecEquiv bits (Clock.clockWeightWord n 0 1 bits false x)).val = 2^bits-1 := by
  rw [Clock.clock_weight_word n 0 1 bits (by decide) false]
  have hc : Clock.rationalClockWeight n 0 1 false x = 1 := by
    simp [Clock.rationalClockWeight,Clock.rationalPolynomialWeight]
  rw [hc]
  simp only [Clock.weightThresholdWord,Equiv.apply_symm_apply,Clock.weightThreshold]
  have he : (2:ℚ)^bits*(1+1)/2 = ((2^bits:ℕ):ℚ) := by
    push_cast
    ring
  rw [he,Nat.floor_natCast]
  exact min_eq_left (Nat.sub_le _ _)

example (n m d : ℕ) (primitive : Bool) (x : Reg n) :
    Clock.clockWeightWord n m d 0 primitive x = (fun j => Fin.elim0 j) := by
  funext j
  exact Fin.elim0 j

example (n m d bits : ℕ) (primitive : Bool) :
    let p := Clock.clockWeightProgram n m d bits primitive
    let C := Clock.clockWeightNodeBound n m d bits primitive
    let gs := q1ComputedMeanSteps p
    reflectionLegal gs ∧ gs.length ≤ 60*C+16*bits^2+30*bits+1 ∧
      QueryCount (reflectionCompile gs) = 0 ∧ GateCount (reflectionCompile gs) = gs.length ∧
      q1ComputedMeanWires p ≤ n+C+4*bits+1 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ :=
  Clock.clock_weight_resources n m d bits primitive

end QuantumAlgorithmResearchTests.DenseHistoryClockArithmeticRegression

import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RetainedRitzPipeline
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false

example (z₁ z₂ : ℤ) (q : ℕ) :
    let R := q1RetainedParameterScan z₁ z₂ q
    R.t₁ = q1DyadicTNumerator z₁ q q ∧ R.t₂ = q1DyadicTNumerator z₂ q q ∧
      R.r₁ = q1DyadicRNumerator z₁ q q q ∧ R.r₂ = q1DyadicRNumerator z₂ q q q ∧
      R.s₁ = q1DyadicSNumerator z₁ q q ∧ R.s₂ = q1DyadicSNumerator z₂ q q :=
  q1_retained_parameter_values z₁ z₂ q

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    q1AngleRetainedRitzCorrectionScan N j l B d b =
      q1AngleRitzCorrectionScan N j l B d b :=
  q1_angle_retained_correction_eq N j l B d b

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    q1AngleRetainedAllRitzCorrectionScan N j l B d b =
      q1AngleAllRitzCorrectionScan N j l B d b :=
  q1_angle_retained_all_eq N j l B d b

example (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    q1AngleRetainedEntryThresholdScan N j l B d b i k =
      q1AngleEntryThresholdScan N j l B d b i k
 :=
  q1_angle_retained_threshold_eq N j l B d b i k

example (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let q := 2*N.size+B+7
    let C := q1AngleRetainedAllRitzCorrectionScan N j l B d b
    let T := q1AngleRetainedEntryThresholdScan N j l B d b i k
    let m := q1SignedThresholdWord b (C.entries i k)
    let D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun u v => (((C.entries u v : ℝ)/(2 : ℝ)^b : ℝ) : ℂ)
    0 < C.denominator ∧
      (∀ u v, -(18*(2 : ℤ)^b) ≤ C.entries u v ∧ C.entries u v ≤ 18*(2 : ℤ)^b) ∧
      (∀ u v, (C.entries u v).natAbs.size ≤ b+6) ∧
      ‖D-q1SymbolRitzCorrection (q1AliasCos N j) (q1AliasCos N l)‖ ≤
        16/(2 : ℝ)^B+15/(2 : ℝ)^d+4/(2 : ℝ)^b ∧
      C.charge ≤ 268435456*(q+d+b+8)^3 ∧
      0 ≤ T.threshold ∧ T.threshold < (2 : ℤ)^(b+6) ∧
      q1ComparisonValue (b+6) m = (C.entries i k : ℝ)/(32*(2 : ℝ)^b) ∧
      T.charge ≤ 536870912*(q+d+b+8)^3 ∧
      ((q1ComparisonFrame (b+6))ᴴ *
        reflectionProgramMatrix (q1ComparisonMeanSteps (b+6)) *
        q1ComparisonFrame (b+6)) m m =
          (((C.entries i k : ℝ)/(32*(2 : ℝ)^b) : ℝ) : ℂ) :=
  q1_angle_retained_pipeline N j l B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_retained_parameter_values
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_retained_correction_eq
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_retained_all_eq
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_retained_threshold_eq
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_retained_pipeline

-- The retained scalar words preserve signed Euclidean floor at zero precision.
example : (q1RetainedParameterScan (-1) 0 0).t₁ = 0 ∧
    (q1RetainedParameterScan (-1) 0 0).t₂ = 3 ∧
    (q1RetainedParameterScan (-1) 0 0).r₁ = -2 ∧
    (q1RetainedParameterScan (-1) 0 0).r₂ = 0 ∧
    (q1RetainedParameterScan (-1) 0 0).s₁ = 12 ∧
    (q1RetainedParameterScan (-1) 0 0).s₂ = 3 := by decide

example : (q1RetainedParameterScan 1 0 0).r₁ = 1 := by decide

-- All three nonconstant zero-mode details are retained.
example : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 5).entries (0,0) (0,0) = 0 := by decide
example : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 5).entries (0,1) (0,1) = 2 := by decide
example : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 5).entries (1,0) (1,0) = 2 := by decide
example : (q1AngleRetainedAllRitzCorrectionScan 1 0 0 0 0 5).entries (1,1) (1,1) = 1 := by decide
example : (q1AngleRetainedEntryThresholdScan 1 0 0 0 0 5 (0,1) (0,1)).threshold = 1026 := by decide

section
attribute [local irreducible] q1AngleRetainedAllRitzCorrectionScan
  q1AngleRetainedEntryThresholdScan

-- A nonzero, unequal frequency pair consumes the real pipeline without a supplied range promise.
example :
    0 ≤ (q1AngleRetainedEntryThresholdScan 4 1 2 8 8 8 (0,1) (1,0)).threshold ∧
      (q1AngleRetainedEntryThresholdScan 4 1 2 8 8 8 (0,1) (1,0)).threshold < (2 : ℤ)^14 := by
  obtain ⟨_,_,_,_,_,hlo,hhi,_,_,_⟩ := q1_angle_retained_pipeline 4 1 2 8 8 8 (0,1) (1,0)
  exact ⟨hlo,hhi⟩
end

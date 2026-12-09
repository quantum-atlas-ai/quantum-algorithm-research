import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedThreshold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open scoped BigOperators
set_option autoImplicit false

example (b : ℕ) (z : ℤ) :
    (q1SignedThresholdScan b z).threshold = z + 32 * (2 : ℤ)^b :=
  q1_signed_threshold_value b z

example (b : ℕ) (z : ℤ)
    (hz : -(18*(2 : ℤ)^b) ≤ z ∧ z ≤ 18*(2 : ℤ)^b) :
    let T := q1SignedThresholdScan b z
    0 ≤ T.threshold ∧ T.threshold < (2 : ℤ)^(b+6) ∧
      ((bitVecEquiv (b+6) (q1SignedThresholdWord b z)).val : ℤ) = T.threshold :=
  q1_signed_threshold_word b z hz

example (b : ℕ) (z : ℤ)
    (hz : -(18*(2 : ℤ)^b) ≤ z ∧ z ≤ 18*(2 : ℤ)^b) :
    let T := q1SignedThresholdScan b z
    T.threshold.natAbs.size ≤ b+6 ∧ T.charge ≤ 64*(b+8)^2 :=
  q1_signed_threshold_charge b z hz

example (b : ℕ) (z : ℤ)
    (hz : -(18*(2 : ℤ)^b) ≤ z ∧ z ≤ 18*(2 : ℤ)^b) :
    let m := q1SignedThresholdWord b z
    q1ComparisonValue (b+6) m = (z : ℝ)/(32*(2 : ℝ)^b) ∧
      ((q1ComparisonFrame (b+6))ᴴ *
        reflectionProgramMatrix (q1ComparisonMeanSteps (b+6)) *
        q1ComparisonFrame (b+6)) m m = (((z : ℝ)/(32*(2 : ℝ)^b) : ℝ) : ℂ) :=
  q1_signed_threshold_mean b z hz

example (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let q := 2*N.size+B+7
    let C := q1AngleAllRitzCorrectionScan N j l B d b
    let T := q1AngleEntryThresholdScan N j l B d b i k
    let m := q1SignedThresholdWord b (C.entries i k)
    0 ≤ T.threshold ∧ T.threshold < (2 : ℤ)^(b+6) ∧
      q1ComparisonValue (b+6) m = (C.entries i k : ℝ)/(32*(2 : ℝ)^b) ∧
      T.charge ≤ 536870912*(q+d+b+8)^3 ∧
      ((q1ComparisonFrame (b+6))ᴴ *
        reflectionProgramMatrix (q1ComparisonMeanSteps (b+6)) *
        q1ComparisonFrame (b+6)) m m =
          (((C.entries i k : ℝ)/(32*(2 : ℝ)^b) : ℝ) : ℂ) ∧
      (q1ComparisonMeanSteps (b+6)).length = 16*(b+6)^2+28*(b+6)+1 ∧
      QueryCount (reflectionCompile (q1ComparisonMeanSteps (b+6))) = 0 :=
  q1_angle_entry_threshold N j l B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_signed_threshold_value
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_signed_threshold_word
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_signed_threshold_charge
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_signed_threshold_mean
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_entry_threshold

-- Signed endpoints include negative values; the offset is never clipped.
example : (q1SignedThresholdScan 0 (-18)).threshold = 14 := by
  rw [q1_signed_threshold_value]; norm_num
example : (q1SignedThresholdScan 0 0).threshold = 32 := by
  rw [q1_signed_threshold_value]; norm_num
example : (q1SignedThresholdScan 0 18).threshold = 50 := by
  rw [q1_signed_threshold_value]; norm_num
example : q1ComparisonValue 6 (q1SignedThresholdWord 0 (-18)) = -(9/16 : ℝ) := by
  have h := (q1_signed_threshold_mean 0 (-18) (by norm_num)).1
  norm_num at h; exact h
example : q1ComparisonValue 8 (q1SignedThresholdWord 2 (-1)) = -(1/128 : ℝ) := by
  have h := (q1_signed_threshold_mean 2 (-1) (by norm_num)).1
  norm_num at h; exact h

-- Identical values use identical threshold words, including the zero-mode branch.
example : q1SignedThresholdWord 0 0 = q1SignedThresholdWord 0 0 := rfl
example : (q1AngleEntryThresholdScan 1 0 0 0 0 5 (0,1) (0,1)).threshold = 1026 := by
  decide
example : q1ComparisonValue 11 (q1SignedThresholdWord 5
    ((q1AngleAllRitzCorrectionScan 1 0 0 0 0 5).entries (0,1) (0,1))) = (1/512 : ℝ) := by
  have hc : (q1AngleAllRitzCorrectionScan 1 0 0 0 0 5).entries (0,1) (0,1) = 2 := by decide
  rw [hc]
  have h := (q1_signed_threshold_mean 5 2 (by norm_num)).1
  norm_num at h; exact h

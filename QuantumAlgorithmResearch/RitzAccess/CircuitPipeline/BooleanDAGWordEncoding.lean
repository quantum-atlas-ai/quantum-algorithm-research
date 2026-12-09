/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncodingData
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivision
public import Mathlib.Data.Nat.Size

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

namespace QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
set_option autoImplicit false

/-- The value of an encoded unsigned word is its input modulo the width power of two. -/
theorem boolean_word_encode_value (w n : ℕ) :
    booleanWordLSBValue w (booleanWordEncode w n) = n % 2^w := by
  simp [booleanWordLSBValue,booleanWordEncode]

/-- Unsigned word encoding recovers the input exactly when its binary size fits the width. -/
theorem boolean_word_encode_exact (w n : ℕ) (hn : n.size ≤ w) :
    booleanWordLSBValue w (booleanWordEncode w n) = n := by
  rw [boolean_word_encode_value,Nat.mod_eq_of_lt (Nat.size_le.mp hn)]

/-- Encoding an integer magnitude with its sign recovers the integer when the magnitude fits the
width. -/
theorem boolean_signed_word_encode_exact (w : ℕ) (z : ℤ) (hz : z.natAbs.size ≤ w) :
    booleanWordSignedValue w (booleanWordEncode w z.natAbs) (decide (z < 0)) = z := by
  rw [booleanWordSignedValue,boolean_word_encode_exact w z.natAbs hz]
  by_cases hneg : z < 0
  · simp [hneg,abs_of_neg hneg]
  · simp [hneg,abs_of_nonneg (le_of_not_gt hneg)]

/-- Encoded signed division agrees with integer division when the numerator magnitude and
denominator fit the width. -/
theorem boolean_encoded_signed_div_value (w : ℕ) (z : ℤ) (D : ℕ)
    (hz : z.natAbs.size ≤ w) (hD : D.size ≤ w) :
    booleanWordEncodedSignedDivValue w z D = z / (D : ℤ) := by
  rw [booleanWordEncodedSignedDivValue,boolean_word_signed_div_value,
    boolean_signed_word_encode_exact w z hz,boolean_word_encode_exact w D hD]

end QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

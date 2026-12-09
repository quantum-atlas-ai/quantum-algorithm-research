/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDivisionData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
set_option autoImplicit false

def booleanWordEncode (w n : ℕ) : Reg w := fun j =>
  (bitVecEquiv w).symm ⟨n % 2^w,Nat.mod_lt _ (by positivity)⟩ (Fin.rev j)

def booleanWordEncodedSignedDivResult (w : ℕ) (z : ℤ) (D : ℕ) : Reg (w+3) :=
  booleanWordSignedDivResult w (booleanWordEncode w z.natAbs) (booleanWordEncode w D) (decide (z < 0))

def booleanWordEncodedSignedDivValue (w : ℕ) (z : ℤ) (D : ℕ) : ℤ :=
  booleanWordSignedDivValue w (booleanWordEncode w z.natAbs) (booleanWordEncode w D) (decide (z < 0))

end QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

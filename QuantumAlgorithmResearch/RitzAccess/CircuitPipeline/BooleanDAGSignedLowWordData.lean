/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedDotData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

namespace QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
set_option autoImplicit false

def booleanSignedWordLow {α : Type*} (w v : ℕ) (hv : v≤w) (a : Fin (w+1) → α) : Fin (v+1) → α :=
  Fin.snoc (fun j => a ⟨j.val,by have := j.isLt; omega⟩) (a (Fin.last w))

end QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

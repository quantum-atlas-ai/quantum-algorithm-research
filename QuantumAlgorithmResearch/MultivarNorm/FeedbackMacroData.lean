module

public import Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointWord

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! # Inlining a feedback macro into original-oracle instructions -/
namespace QuantumAlgorithmResearch.MultivarNorm


/-- A backward macro is its complete actual adjoint, including every fixed gate. -/
noncomputable def feedbackExpandWord {H : Type*} (word : List (AdjointStep H)) :
    List (AdjointStep H) → List (AdjointStep H)
  | [] => []
  | .gate V :: cs => .gate V :: feedbackExpandWord word cs
  | .forward :: cs => word ++ feedbackExpandWord word cs
  | .backward :: cs => adjointCircuit word ++ feedbackExpandWord word cs

end QuantumAlgorithmResearch.MultivarNorm

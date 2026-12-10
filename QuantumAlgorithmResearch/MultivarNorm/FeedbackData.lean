module

public import Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointWord
public import Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! # Paid-query words for zero-node feedback elimination

The fixed frame swap depends only on known ancillary frames. The unknown
image `U * a` occurs in theorem statements, never as a fixed gate instruction.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

variable {H R : Type*} [Fintype H] [Fintype R] [DecidableEq H] [DecidableEq R]

/-- Swap orthogonal isometric frames, fixing their orthogonal complement. -/
noncomputable def feedbackFrameSwap (a s : Matrix H R ℂ) : Matrix H H ℂ :=
  1 - a * aᴴ - s * sᴴ + a * sᴴ + s * aᴴ

/-- Two charged calls implement the transposition of a node and its unknown image. -/
noncomputable def feedbackStepWord (a s : Matrix H R ℂ) : List (AdjointStep H) :=
  [.gate (feedbackFrameSwap a s), .forward, .gate (feedbackFrameSwap a s),
    .backward, .gate (feedbackFrameSwap a s)]

end QuantumAlgorithmResearch.MultivarNorm

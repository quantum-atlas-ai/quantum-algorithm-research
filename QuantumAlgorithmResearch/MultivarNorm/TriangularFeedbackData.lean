module

public import QuantumAlgorithmResearch.MultivarNorm.FeedbackData
public import Qatlib.Concepts.QspSimulation.Achievability.CircuitWellFormed

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! # A three-query word for the triangular joint layout

Two known ancillary-frame swaps and three charged calls to the same original
oracle. The saved frame belongs to its exact identity channel.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

variable {H R : Type*} [Fintype H] [Fintype R] [DecidableEq H] [DecidableEq R]

/-- Product-order code: chronologically U, swap(b,s), U†, swap(a,s), U. -/
noncomputable def triangularFeedbackWord (a b s : Matrix H R ℂ) :
    List (AdjointStep H) :=
  [.forward, .gate (feedbackFrameSwap a s), .backward,
    .gate (feedbackFrameSwap b s), .forward]

end QuantumAlgorithmResearch.MultivarNorm

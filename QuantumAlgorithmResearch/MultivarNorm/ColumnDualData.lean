module

public import Qatlib.Concepts.QspSimulation.Achievability.CircuitWellFormed
public import Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! # Circuit data for adjoint duality of column and row access

This syntax transformation is independent of any unproved synthesis theorem.
Applying it to a row compiler is conditional on obtaining that compiler's
actual circuit and its full correctness proof.
-/
namespace QuantumAlgorithmResearch.MultivarNorm



/-- A word containing gates and forward oracle calls only. -/
def ForwardOnly {H : Type*} : List (AdjointStep H) → Prop
  | [] => True
  | .gate _ :: cs => ForwardOnly cs
  | .forward :: cs => ForwardOnly cs
  | .backward :: _ => False

/-- Reverse and adjoint gates while cancelling the two query-direction swaps. -/
noncomputable def columnDualCircuit {H : Type*} (cs : List (AdjointStep H)) :
    List (AdjointStep H) := adjointCircuit (cs.map swapQueries)

end QuantumAlgorithmResearch.MultivarNorm

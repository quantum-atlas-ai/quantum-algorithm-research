module

public import QuantumAlgorithmResearch.MultivarNorm.ColumnDualData

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit

/-! # Conditional circuit transfer under adjoint duality

These proofs reverse a complete counted circuit and preserve its actual
rectangular projected encoding. They do not supply or assume a row synthesis
algorithm. Query-direction cancellation is proved on the instruction list.
-/

namespace QuantumAlgorithmResearch.MultivarNorm

open Matrix

private theorem forwardOnly_append {H : Type*} (cs ds : List (AdjointStep H)) :
    ForwardOnly (cs ++ ds) ↔ ForwardOnly cs ∧ ForwardOnly ds := by
  induction cs with
  | nil => simp [ForwardOnly]
  | cons c cs ih => cases c <;> simp [ForwardOnly, ih]

private theorem columnDualCircuit_forwardOnly {H : Type*} (cs : List (AdjointStep H)) :
    ForwardOnly cs → ForwardOnly (columnDualCircuit cs) := by
  induction cs with
  | nil => simp [columnDualCircuit, Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit, ForwardOnly]
  | cons c cs ih =>
    intro hcs
    cases c with
    | gate V =>
      change ForwardOnly (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit (cs.map swapQueries) ++ [.gate Vᴴ])
      exact (forwardOnly_append _ _).mpr ⟨ih hcs, by trivial⟩
    | forward =>
      change ForwardOnly (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit (cs.map swapQueries) ++ [.forward])
      exact (forwardOnly_append _ _).mpr ⟨ih hcs, by trivial⟩
    | backward => exact False.elim hcs

/-- Full circuit adjoint duality preserves semantics, charged costs, forward-only
access and every fixed-gate unitarity obligation. -/
theorem column_duality {H : Type} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (cs : List (AdjointStep H)) :
    evaluate U (columnDualCircuit cs) = (evaluate Uᴴ cs)ᴴ ∧
    adjointQueryCount (columnDualCircuit cs) = adjointQueryCount cs ∧
    adjointGateCount (columnDualCircuit cs) = adjointGateCount cs ∧
    (ForwardOnly cs → ForwardOnly (columnDualCircuit cs)) ∧
    (WellFormedAdjointCircuit cs → WellFormedAdjointCircuit (columnDualCircuit cs)) := by
  refine ⟨?_, ?_, ?_, columnDualCircuit_forwardOnly cs, ?_⟩
  · simp only [columnDualCircuit, evaluate_adjointCircuit, evaluate_swapQueries]
  · simp only [columnDualCircuit, adjointQueryCount_adjointCircuit,
      adjointQueryCount_swapQueries]
  · simp only [columnDualCircuit, adjointGateCount_adjointCircuit,
      adjointGateCount_swapQueries]
  · intro hcs
    exact hcs.swapQueries.adjointCircuit

/-- Rectangular frames swap under the complete circuit transformation; the
result remains a genuine unitary encoding, including both frame isometries. -/
theorem column_duality_encoding {H I O : Type} [Fintype H] [_unusedFintypeI : Fintype I] [_unusedFintypeO : Fintype O]
    [DecidableEq H] [DecidableEq I] [DecidableEq O]
    (U : Matrix H H ℂ) (cs : List (AdjointStep H))
    (A : Matrix O I ℂ) (L : Matrix H O ℂ) (R : Matrix H I ℂ)
    (h : ProjectedUnitaryEncoding A (evaluate Uᴴ cs) L R) :
    ProjectedUnitaryEncoding Aᴴ (evaluate U (columnDualCircuit cs)) R L := by
  rw [(column_duality U cs).1]
  exact h.adjoint

end QuantumAlgorithmResearch.MultivarNorm

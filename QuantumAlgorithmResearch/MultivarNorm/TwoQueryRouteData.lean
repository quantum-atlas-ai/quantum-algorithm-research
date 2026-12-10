module

public import QuantumAlgorithmResearch.MultivarNorm.OneQuerySignalData
public import QuantumAlgorithmResearch.MultivarNorm.ColumnDualData

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! # A single failure bit between two original forward queries

The known numerical gate acts between the queries. Both queries leave the
copy label untouched, so a failed numerical routing cannot return to the
selected copy during the second query. No controlled unknown oracle occurs.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Kronecker

variable {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]

/-- Product order: original query, known routing, original query. -/
noncomputable def twoQueryRouteWord (D : Matrix (X ⊕ X) (X ⊕ X) ℂ) :
    List (AdjointStep ((X ⊕ X) × S)) :=
  [.forward, .gate (D ⊗ₖ (1 : Matrix S S ℂ)), .forward]

end QuantumAlgorithmResearch.MultivarNorm

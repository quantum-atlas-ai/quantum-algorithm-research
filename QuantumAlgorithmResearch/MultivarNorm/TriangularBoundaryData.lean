module

public import Mathlib.Analysis.Normed.Module.Basic
/-! # Data for the triangular forward-query saturation obstruction

The three coordinates are an identity sector and the two active oracle labels.
Energy is the sum of their squared norms, including any coefficient memory in E.
The known interleavers can be any energy contractions. Mapping arbitrary quantum
circuits to this model still requires the completion-phase extraction bridge.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Identity and two active sectors, with coefficient memory in E. -/
structure TriState (E : Type*) where
  idle : E
  left : E
  right : E

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared norm of the orthogonal sum of all three sectors. -/
noncomputable def triEnergy (s : TriState E) : ℝ :=
  ‖s.idle‖ ^ 2 + ‖s.left‖ ^ 2 + ‖s.right‖ ^ 2

/-- A fixed known interleaver, independent of which query instance is used. -/
structure TriGate (E : Type*) [NormedAddCommGroup E] where
  apply : TriState E → TriState E
  contractive : ∀ s, triEnergy (apply s) ≤ triEnergy s

/-- A chronological word of fixed gates and charged designated-corner calls. -/
inductive TriStep (E : Type*) [NormedAddCommGroup E] where
  | gate : TriGate E → TriStep E
  | query : TriStep E

/-- Evaluate the actual chronological interleaver/query word. -/
noncomputable def triRun (oracle : TriState E → TriState E) :
    List (TriStep E) → TriState E → TriState E
  | [], s => s
  | .gate g :: cs, s => triRun oracle cs (g.apply s)
  | .query :: cs, s => triRun oracle cs (oracle s)

/-- A=0, B=1, so the active block is [[0,1],[0,0]]. -/
def triQueryBoundary0 (s : TriState E) : TriState E := ⟨s.idle, s.right, 0⟩

/-- A=B=0, so only the supplied identity sector survives. -/
def triQueryZero (s : TriState E) : TriState E := ⟨s.idle, 0, 0⟩

/-- The zero vector in every sector. -/
def triZeroState (E : Type*) [Zero E] : TriState E := ⟨0, 0, 0⟩

variable [NormedSpace ℝ E]

/-- A=1/2, B=3/4, another norm-one triangular boundary block. -/
noncomputable def triQueryBoundaryHalf (s : TriState E) : TriState E :=
  ⟨s.idle, (1/2 : ℝ) • s.left + (3/4 : ℝ) • s.right, (1/2 : ℝ) • s.right⟩

end QuantumAlgorithmResearch.MultivarNorm

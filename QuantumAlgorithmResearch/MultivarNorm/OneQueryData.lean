module

public import Qatlib.Concepts.QspSimulation.Achievability.CircuitWellFormed
public import Mathlib.Data.Matrix.Block

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! # A numerical two-gate, one-query macro

The extra copy is a memory register. Both copies see the same raw oracle;
the circuit contains one unconditional query instruction. Numerical dilations
act on the complete copy space, retaining every failure component.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

variable {X R : Type*}

/-- The selected clean copy of a rectangular numerical frame. -/
def oneQueryClean (J : Matrix X R ℂ) : Matrix (X ⊕ X) R ℂ :=
  Matrix.fromRows J 0

variable [Fintype X] [DecidableEq X]

/-- Memory amplification of the original oracle, with no controlled access. -/
def oneQueryCopy (U : Matrix X X ℂ) : Matrix (X ⊕ X) (X ⊕ X) ℂ :=
  Matrix.fromBlocks U 0 0 U

/-- Product order: numerical preparation, one raw query, numerical collection. -/
noncomputable def oneQueryWord (D P : Matrix (X ⊕ X) (X ⊕ X) ℂ) :
    List (AdjointStep (X ⊕ X)) := [.gate D, .forward, .gate P]

end QuantumAlgorithmResearch.MultivarNorm

import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeData
import Mathlib.Analysis.Matrix.PosDef
set_option backward.isDefEq.respectTransparency false
/-!
Independent comparison objects for the ORIGINAL assembled nodal Schur matrix.
These definitions neither redefine that matrix nor assume its correctness,
positivity, invertibility, spectral bounds, or Ritz factorization.
No execution program or finite-precision inverse is specified here.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false

/-- Three normalized new-parity Hadamard columns; no frequency phase. -/
noncomputable def q1NodalNewNodeParityHadamard :
    Matrix (Fin 2 × Fin 2) (Fin 3) ℂ :=
  fun e d => ((q1NodalNewNodeParitySign e d / 2 : ℝ) : ℂ)

/-- Omitted old-parity Hadamard column, of norm one. -/
noncomputable def q1NodalNewNodeOldParityColumn :
    Matrix (Fin 2 × Fin 2) Unit ℂ := fun _ _ => 1 / 2

/-- Original interpolation amplitudes; at k=0 this is e00. -/
noncomputable def q1NodalNewNodeAmplitudeColumn (N : ℕ)
    (k : Fin N × Fin N) : Matrix (Fin 2 × Fin 2) Unit ℂ :=
  fun e _ => (q1NodalAliasV (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ)

/-- Dimensionless original fine stiffness symbol, without h^-2. -/
noncomputable def q1NodalNewNodeFineSymbolBlock (N : ℕ)
    (k : Fin N × Fin N) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal (fun e =>
    (q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ))

/-- Actual original negative column phase; its adjoint occurs in L. -/
noncomputable def q1NodalNewNodeColumnPhaseDiagonal (N : ℕ)
    (k : Fin N × Fin N) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (q1NodalNewNodeColumnPhase N k)

/-- Explicit uniformly bounded left inverse, including the literal zero mode. -/
noncomputable def q1NodalNewNodeLeftInverseBlock (N : ℕ)
    (k : Fin N × Fin N) : Matrix (Fin 3) (Fin 2 × Fin 2) ℂ :=
  (q1NodalNewNodeColumnPhaseDiagonal N k)ᴴ *
    (q1NodalNewNodeParityHadamard)ᴴ *
    (1 - (2 : ℂ) • (q1NodalNewNodeAmplitudeColumn N k *
      (q1NodalNewNodeOldParityColumn)ᴴ))

/-- Separate Fourier Gram candidate; not a definition of original assembled Sigma. -/
noncomputable def q1NodalNewNodeSchurFourierBlock (N : ℕ) [NeZero N]
    (k : Fin N × Fin N) : Matrix (Fin 3) (Fin 3) ℂ :=
  (q1NodalNewNodeLiftFourierBlock N k)ᴴ *
    q1NodalNewNodeFineSymbolBlock N k * q1NodalNewNodeLiftFourierBlock N k

/-- Explicit inverse candidate, built from the already original D0 block. -/
noncomputable def q1NodalNewNodeSchurInverseBlock (N : ℕ) [NeZero N]
    (k : Fin N × Fin N) : Matrix (Fin 3) (Fin 3) ℂ :=
  q1NodalNewNodeLeftInverseBlock N k * q1NodalRationalRitzBlock N k *
    (q1NodalNewNodeLeftInverseBlock N k)ᴴ

noncomputable def q1NodalNewNodeLeftInverseFamily (N : ℕ) :
    Matrix (Q1NodalNewNodeCoords N) (Q1AliasCoords N) ℂ :=
  fun a b => if a.2 = b.2 then q1NodalNewNodeLeftInverseBlock N a.2 a.1 b.1 else 0

noncomputable def q1NodalNewNodeSchurFourierFamily (N : ℕ) [NeZero N] :
    Matrix (Q1NodalNewNodeCoords N) (Q1NodalNewNodeCoords N) ℂ :=
  fun a b => if a.2 = b.2 then q1NodalNewNodeSchurFourierBlock N a.2 a.1 b.1 else 0

noncomputable def q1NodalNewNodeSchurInverseFamily (N : ℕ) [NeZero N] :
    Matrix (Q1NodalNewNodeCoords N) (Q1NodalNewNodeCoords N) ℂ :=
  fun a b => if a.2 = b.2 then q1NodalNewNodeSchurInverseBlock N a.2 a.1 b.1 else 0

/-- Candidate in the ORIGINAL physical new-node labels. -/
noncomputable def q1NodalNewNodeSchurInverseCandidate (N : ℕ) [NeZero N] :
    Matrix (Q1NodalNewNodeCoords N) (Q1NodalNewNodeCoords N) ℂ :=
  q1NodalNewNodeCoarseFourier N * q1NodalNewNodeSchurInverseFamily N *
    (q1NodalNewNodeCoarseFourier N)ᴴ

end QuantumAlgorithmResearch.RitzQuantumAccess

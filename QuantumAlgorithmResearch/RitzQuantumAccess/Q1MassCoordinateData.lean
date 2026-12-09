import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitudeData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalQFTData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-! Complete mass-Fourier coefficient coordinates and an independently assembled
new-node lift and Schur complement. The analysis map is not an isometric port.
No execution word or block-encoding promise is part of these definitions. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

/-- Complete positive Fourier QFT on a single actual M×M grid. -/
noncomputable def q1MassCoordinateFourier2D (M : ℕ) :
    Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  QFTMatrix M ⊗ₖ QFTMatrix M

/-- Complete fine-frequency mass weight, independently from the alias producer. -/
noncomputable def q1MassCoordinateWeight2D (M : ℕ) (i : Fin M × Fin M) : ℝ :=
  Real.sqrt ((2+q1PeriodicCos M i.1)*(2+q1PeriodicCos M i.2))/3

/-- T_M=diag(q_M) Q_M†; maps reduced nodal vectors to complete mass-Fourier
coefficient vectors. This contraction is not a success-frame isometry. -/
noncomputable def q1MassCoordinateAnalysis2D (M : ℕ) :
    Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  Matrix.diagonal (fun i => (q1MassCoordinateWeight2D M i : ℂ)) *
    (q1MassCoordinateFourier2D M)ᴴ

/-- Literal relabelling (e,k)↦e*N+k, separately on each fine frequency axis.
This is distinct from the new physical-node map 2*j+parity. -/
noncomputable def q1MassCoordinateAliasToFine (N : ℕ) :
    Matrix (Fin (2*N) × Fin (2*N)) (Q1AliasCoords N) ℂ :=
  fun i a => if i=q1NodalAliasIndex2D N a then 1 else 0

/-- The very same scalar as G120, in the full original grouped alias order. -/
noncomputable def q1MassCoordinateAliasDiagonal (N : ℕ) :
    Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.diagonal (fun a => (q1MassAmplitude N a.2 a.1 : ℂ))

/-- Original mean-free h-scaled new-node frame transported by the explicit T.
Its right domain is original physical coarse nodes, not coarse Fourier modes. -/
noncomputable def q1MassNewNodeFrame (N : ℕ) :
    Matrix (Fin (2*N) × Fin (2*N)) (Q1NodalNewNodeCoords N) ℂ :=
  q1MassCoordinateAnalysis2D (2*N)*q1NodalNewNodeFrame N

/-- Fine coordinates are mass-Fourier; coarse coordinates remain reduced nodal.
This is not q1PeriodicMassTransfer2D, which changes BOTH coordinate systems. -/
noncomputable def q1MassNewNodeCoarseNodalTransfer (N : ℕ) :
    Matrix (Fin (2*N) × Fin (2*N)) (Fin N × Fin N) ℂ :=
  q1MassCoordinateAnalysis2D (2*N)*q1PeriodicReducedTransfer2D N

/-- Assemble E_m using the independently original complete mass energy. -/
noncomputable def q1MassNewNodeCoupling (N : ℕ) :
    Matrix (Fin N × Fin N) (Q1NodalNewNodeCoords N) ℂ :=
  (q1MassNewNodeCoarseNodalTransfer N)ᴴ*q1PeriodicEnergy2D (2*N)*q1MassNewNodeFrame N

/-- Original coarse reduced Green and actual mean-free frame determine J_m.
It is not defined from a proposed R block, Schur inverse or D target. -/
noncomputable def q1MassNewNodeRitzLift (N : ℕ) [NeZero N] :
    Matrix (Fin (2*N) × Fin (2*N)) (Q1NodalNewNodeCoords N) ℂ :=
  q1MassNewNodeFrame N-q1MassNewNodeCoarseNodalTransfer N*
    q1PeriodicReducedGreen2D N*q1MassNewNodeCoupling N

/-- Independent transformed assembly, to be proved equal to original Sigma.
No inverse or positivity is included in this definition. -/
noncomputable def q1MassNewNodeSchur (N : ℕ) [NeZero N] :
    Matrix (Q1NodalNewNodeCoords N) (Q1NodalNewNodeCoords N) ℂ :=
  (q1MassNewNodeFrame N)ᴴ*q1PeriodicEnergy2D (2*N)*q1MassNewNodeFrame N-
    (q1MassNewNodeCoupling N)ᴴ*q1PeriodicReducedGreen2D N*q1MassNewNodeCoupling N

end QuantumAlgorithmResearch.RitzQuantumAccess

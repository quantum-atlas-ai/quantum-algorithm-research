import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitzData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReducedTransferData
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-!
Original assembled nodal new-node detail/Schur objects and separate
Fourier formulas. The original J is not defined from its proposed Fourier block.
There is no execution word, circuit or access theorem in these data.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

/-- New parity (01,10,11), then original physical coarse node or frequency. -/
abbrev Q1NodalNewNodeCoords (N : ℕ) := Fin 3 × (Fin N × Fin N)

/-- Literal new physical fine node 2*j+p, not alias frequency e*N+k. -/
def q1NodalNewNodeIndex (N : ℕ) (a : Q1NodalNewNodeCoords N) :
    Fin (2*N) × Fin (2*N) :=
  (⟨2*a.2.1.val+(q1DetailIndex a.1).1.val, by
      have hj := a.2.1.isLt
      have hp := (q1DetailIndex a.1).1.isLt
      omega⟩,
   ⟨2*a.2.2.val+(q1DetailIndex a.1).2.val, by
      have hj := a.2.2.isLt
      have hp := (q1DetailIndex a.1).2.isLt
      omega⟩)

/-- Original nodal inclusion of exactly the three new parity classes. -/
noncomputable def q1NodalNewNodeInclusion (N : ℕ) :
    Matrix (Fin (2*N) × Fin (2*N)) (Q1NodalNewNodeCoords N) ℂ :=
  fun i a => if i=q1NodalNewNodeIndex N a then 1 else 0

/-- Original normalized-constant orthogonal complement, in physical nodal labels. -/
noncomputable def q1NodalMeanFreeProjector2D (N : ℕ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  1 - Matrix.of (fun i j => q1PeriodicReducedConstant2D N i *
    star (q1PeriodicReducedConstant2D N j))

/-- The fine mesh width; its square is q1RitzMeshScale N. -/
noncomputable def q1NodalNewNodeMesh (N : ℕ) : ℝ :=
  1/(((2*N : ℕ) : ℝ))

/-- Energy-scaled, mean-zero representative of the original new-node frame. -/
noncomputable def q1NodalNewNodeFrame (N : ℕ) :
    Matrix (Fin (2*N) × Fin (2*N)) (Q1NodalNewNodeCoords N) ℂ :=
  (q1NodalNewNodeMesh N : ℂ) •
    (q1NodalMeanFreeProjector2D (2*N) * q1NodalNewNodeInclusion N)

/-- Fine reduced stiffness from the existing assembled original stiffness. -/
noncomputable def q1NodalNewNodeFineStiffness (N : ℕ) :
    Matrix (Fin (2*N) × Fin (2*N)) (Fin (2*N) × Fin (2*N)) ℂ :=
  ((((2*N : ℕ) : ℂ))^2) • q1PeriodicStiffness2D (2*N)

/-- Coarse reduced stiffness; useful for explicit actual Galerkin consumers. -/
noncomputable def q1NodalNewNodeCoarseStiffness (N : ℕ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  ((N : ℂ)^2) • q1PeriodicStiffness2D N

/-- E=P† A_f W_h for the original assembled objects. -/
noncomputable def q1NodalNewNodeCoupling (N : ℕ) :
    Matrix (Fin N × Fin N) (Q1NodalNewNodeCoords N) ℂ :=
  (q1PeriodicReducedTransfer2D N)ᴴ * q1NodalNewNodeFineStiffness N *
    q1NodalNewNodeFrame N

/-- Original J_h=W_h-P G_c E, using the existing mean-zero coarse Green. -/
noncomputable def q1NodalNewNodeRitzLift (N : ℕ) [NeZero N] :
    Matrix (Fin (2*N) × Fin (2*N)) (Q1NodalNewNodeCoords N) ℂ :=
  q1NodalNewNodeFrame N -
    q1PeriodicReducedTransfer2D N * q1PeriodicReducedGreen2D N *
      q1NodalNewNodeCoupling N

/-- Original energy-scaled Schur complement; no invertibility is assumed here. -/
noncomputable def q1NodalNewNodeSchur (N : ℕ) [NeZero N] :
    Matrix (Q1NodalNewNodeCoords N) (Q1NodalNewNodeCoords N) ℂ :=
  (q1NodalNewNodeFrame N)ᴴ * q1NodalNewNodeFineStiffness N *
    q1NodalNewNodeFrame N -
    (q1NodalNewNodeCoupling N)ᴴ * q1PeriodicReducedGreen2D N *
      q1NodalNewNodeCoupling N

/-- Positive coarse Fourier synthesis separately on each actual new parity. -/
noncomputable def q1NodalNewNodeCoarseFourier (N : ℕ) :
    Matrix (Q1NodalNewNodeCoords N) (Q1NodalNewNodeCoords N) ℂ :=
  fun a b => if a.1=b.1 then (QFTMatrix N ⊗ₖ QFTMatrix N) a.2 b.2 else 0

/-- Parity-Hadamard sign in original q1DetailIndex order 01,10,11. -/
def q1NodalNewNodeParitySign (e : Fin 2 × Fin 2) (d : Fin 3) : ℝ :=
  (-1 : ℝ)^(e.1.val*(q1DetailIndex d).1.val+e.2.val*(q1DetailIndex d).2.val)

/-- Negative adjoint-Fourier phase of the actual node offset p. -/
noncomputable def q1NodalNewNodeColumnAngle (N : ℕ) (k : Fin N × Fin N)
    (d : Fin 3) : ℝ :=
  -Real.pi * ((k.1.val : ℝ)*((q1DetailIndex d).1.val : ℝ)+
    (k.2.val : ℝ)*((q1DetailIndex d).2.val : ℝ))/(N : ℝ)

noncomputable def q1NodalNewNodeColumnPhase (N : ℕ) (k : Fin N × Fin N)
    (d : Fin 3) : ℂ :=
  Complex.exp ((q1NodalNewNodeColumnAngle N k d : ℂ)*Complex.I)

/-- Separate proposed Fourier formula for the original unprojected S_new. -/
noncomputable def q1NodalNewNodeRawFourierBlock (N : ℕ) (k : Fin N × Fin N) :
    Matrix (Fin 2 × Fin 2) (Fin 3) ℂ :=
  fun e d => ((q1NodalNewNodeParitySign e d/2 : ℝ) : ℂ) *
    q1NodalNewNodeColumnPhase N k d

/-- Mean-free removes only the unique fine constant at coarse k=0, e=00. -/
noncomputable def q1NodalNewNodeFrameFourierBlock (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    Matrix (Fin 2 × Fin 2) (Fin 3) ℂ :=
  fun e d => if k=(0,0) ∧ e=(0,0) then 0 else
    q1NodalNewNodeRawFourierBlock N k e d

/-- The three exact coupling numerators T_p, in parity order 01,10,11. -/
noncomputable def q1NodalNewNodeCouplingNumerator (c₁ c₂ : ℝ) (d : Fin 3) : ℝ :=
  ![c₂*(1-c₁^2), c₁*(1-c₂^2), 0] d

/-- Proposed real rational J0 block, without column phase or outer h.
This formula does not define the original assembled Ritz lift above. -/
noncomputable def q1NodalNewNodeRationalLiftBlock (N : ℕ) [NeZero N]
    (k : Fin N × Fin N) : Matrix (Fin 2 × Fin 2) (Fin 3) ℝ :=
  fun e d =>
    if k=(0,0) then
      if e=(0,0) then 0 else q1NodalNewNodeParitySign e d/2
    else
      let c₁ := q1AliasCos N k.1
      let c₂ := q1AliasCos N k.2
      q1NodalNewNodeParitySign e d/2 -
        q1NodalAliasV c₁ c₂ e*q1NodalNewNodeCouplingNumerator c₁ c₂ d /
          q1NodalAliasG c₁ c₂

noncomputable def q1NodalNewNodeLiftFourierBlock (N : ℕ) [NeZero N]
    (k : Fin N × Fin N) : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ :=
  fun e d => (q1NodalNewNodeRationalLiftBlock N k e d : ℂ) *
    q1NodalNewNodeColumnPhase N k d

/-- All coarse-frequency frame blocks, in actual alias/detail label order. -/
noncomputable def q1NodalNewNodeFrameFourierFamily (N : ℕ) [NeZero N] :
    Matrix (Q1AliasCoords N) (Q1NodalNewNodeCoords N) ℂ :=
  fun a b => if a.2=b.2 then q1NodalNewNodeFrameFourierBlock N a.2 a.1 b.1 else 0

/-- All proposed J0 blocks; correctness is a separate exact Fourier obligation. -/
noncomputable def q1NodalNewNodeLiftFourierFamily (N : ℕ) [NeZero N] :
    Matrix (Q1AliasCoords N) (Q1NodalNewNodeCoords N) ℂ :=
  fun a b => if a.2=b.2 then q1NodalNewNodeLiftFourierBlock N a.2 a.1 b.1 else 0

end QuantumAlgorithmResearch.RitzQuantumAccess

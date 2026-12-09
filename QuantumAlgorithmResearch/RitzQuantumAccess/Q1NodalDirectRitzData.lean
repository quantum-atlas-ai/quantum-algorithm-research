import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Prod
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalAliasData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicReducedBridgeData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RitzMatrixData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-!
# Unrotated nodal Fourier targets for direct reduced Ritz access

These G103 data record the original assembled correction in unrotated fine
Fourier coordinates. Natural signed cosines and the integer joint-zero branch
are retained, including N=1/2. The rational formula was previously derived in
an earlier research draft; its identity with the existing operator remains an obligation.
No circuit, access promise or semantic proposition is stored in these data.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Kronecker
set_option autoImplicit false

/-- Grouped alias bits/frequencies mapped to the original two fine frequencies.
Each coordinate is e*N+k, rather than the node interpolation order2*k+parity. -/
def q1NodalAliasIndex2D (N : ℕ) :
    Q1AliasCoords N ≃ (Fin (2*N) × Fin (2*N)) :=
  (q1AliasTensorShuffle N).trans
    (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)

/-- Complete unrotated nodal Fourier synthesis, using every original fine mode. -/
noncomputable def q1NodalAliasFourier2D (N : ℕ) :
    Matrix (Fin (2*N) × Fin (2*N)) (Q1AliasCoords N) ℂ :=
  (QFTMatrix (2*N) ⊗ₖ QFTMatrix (2*N)).submatrix id
    (q1NodalAliasIndex2D N)

/-- The cosine of the original fine alias indexed by e. -/
noncomputable def q1NodalSignedCos (c : ℝ) (e : Fin 2) : ℝ :=
  if e = 0 then c else -c

/-- Raw assembled two-dimensional nodal stiffness symbol in one fine alias. -/
noncomputable def q1NodalAliasMu (c₁ c₂ : ℝ) (e : Fin 2 × Fin 2) : ℝ :=
  let x := q1NodalSignedCos c₁ e.1
  let y := q1NodalSignedCos c₂ e.2
  (2/3 : ℝ) * (4-x-y-2*x*y)

/-- Reduced interpolation amplitudes; they are not a unit vector. -/
noncomputable def q1NodalAliasV (c₁ c₂ : ℝ) (e : Fin 2 × Fin 2) : ℝ :=
  (1+q1NodalSignedCos c₁ e.1) * (1+q1NodalSignedCos c₂ e.2) / 4

/-- One quarter of the actual coarse raw stiffness symbol at the same label. -/
noncomputable def q1NodalAliasG (c₁ c₂ : ℝ) : ℝ :=
  (1-c₁^2)+(1-c₂^2)-(4/3 : ℝ)*(1-c₁^2)*(1-c₂^2)

/-- All fine nonconstant reciprocals above the single coarse constant label. -/
noncomputable def q1NodalRitzZeroBlock2D :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal (fun e : Fin 2 × Fin 2 =>
    if e = (0,0) then 0 else if e = (1,1) then (3/8 : ℂ) else (1/4 : ℂ))

/-- Exact original-coordinate rational correction, with the original integer
zero-frequency branch instead of a continuous nonzero-branch extension. -/
noncomputable def q1NodalRationalRitzBlock (N : ℕ) [NeZero N]
    (k : Fin N × Fin N) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if k = (0,0) then q1NodalRitzZeroBlock2D
  else
    let c₁ := q1AliasCos N k.1
    let c₂ := q1AliasCos N k.2
    Matrix.diagonal (fun e : Fin 2 × Fin 2 => (q1NodalAliasMu c₁ c₂ e : ℂ)⁻¹) -
      Matrix.of (fun e f : Fin 2 × Fin 2 =>
        ((q1NodalAliasV c₁ c₂ e * q1NodalAliasV c₁ c₂ f /
          q1NodalAliasG c₁ c₂ : ℝ) : ℂ))

/-- Full coarse-frequency direct sum, in the existing Q1AliasCoords order. -/
noncomputable def q1NodalRationalRitzFamily (N : ℕ) [NeZero N] :
    Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.blockDiagonal (q1NodalRationalRitzBlock N)

end QuantumAlgorithmResearch.RitzQuantumAccess

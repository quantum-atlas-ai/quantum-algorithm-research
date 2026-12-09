import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AliasData
import Qatlib.Concepts.QuditTeleport.TeleportCore.Transform
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-!
# Complete physical mass coordinates of a periodic Q1 grid

The full Fourier matrix is normalized by the actual positive mass symbols.
The resulting frame is physical mass-orthonormal, not nodal Euclidean-unitary.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

/-- Inverse square roots of the complete periodic mass spectrum. -/
noncomputable def q1PeriodicNormalizer (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k => (Real.sqrt (q1PeriodicMassSymbol N k) : ℂ)⁻¹

/-- Synthesis of physical mass coordinates using all Fourier frequencies. -/
noncomputable def q1PeriodicFrame (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  QFTMatrix N * q1PeriodicNormalizer N

/-- The candidate physical stiffness symbol with its actual mesh-width factor. -/
noncomputable def q1PeriodicEnergySymbol (N : ℕ) (k : Fin N) : ℝ :=
  (N : ℝ) ^ 2 * q1Lambda (q1PeriodicCos N k)

/-- The complete candidate physical-coordinate stiffness, not an assumed equality. -/
noncomputable def q1PeriodicEnergy (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k => (q1PeriodicEnergySymbol N k : ℂ)

end QuantumAlgorithmResearch.RitzQuantumAccess

import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRitzCorrectionData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalAliasData
set_option backward.isDefEq.respectTransparency false
/-!
# Decoded all-frequency executed Ritz blocks and global physical-grid transport

Decoding the 16 integer outputs of `q1AngleAllRitzCorrectionScan N j l B d b` by
`2^b` yields the 4x4 complex matrix `q1AngleExecutedRitzBlock N j l B d b` for
every coarse frequency pair `(j, l) : Fin N × Fin N` (including `(0, 0)`).
Assembling all `N × N` frequency blocks along `Matrix.blockDiagonal` and
conjugating by the unitary 2D alias-to-Fourier transform `q1PeriodicAliasTransform2D N`
produces the executed physical-grid Ritz operator `q1PeriodicExecutedRitz2D N B d b`.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

/-- Decoded 4x4 complex Ritz correction block from the executed integer pipeline at scale `2^b`. -/
noncomputable def q1AngleExecutedRitzBlock (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let C := q1AngleAllRitzCorrectionScan N j l B d b
  fun i m => (((C.entries i m : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ)

/-- Global `4N² × 4N²` block-diagonal executed Ritz correction operator in alias coordinates. -/
noncomputable def q1AliasBlockExecutedCorrection (N : ℕ) [NeZero N] (B d b : ℕ) :
    Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.blockDiagonal fun k : Fin N × Fin N =>
    q1AngleExecutedRitzBlock N k.1 k.2 B d b

/-- Executed two-level Ritz operator transported to the full `2N × 2N` physical mass-coordinate grid. -/
noncomputable def q1PeriodicExecutedRitz2D (N : ℕ) [NeZero N] (B d b : ℕ) :
    Matrix (Fin (2 * N) × Fin (2 * N)) (Fin (2 * N) × Fin (2 * N)) ℂ :=
  q1PeriodicAliasTransform2D N *
    ((q1FineEnergyScale N)⁻¹ • q1AliasBlockExecutedCorrection N B d b) *
    (q1PeriodicAliasTransform2D N)ᴴ

end QuantumAlgorithmResearch.RitzQuantumAccess

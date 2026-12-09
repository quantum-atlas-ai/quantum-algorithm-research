import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonSignedBridgeData
set_option backward.isDefEq.respectTransparency false
/-!
# Physical mass, reduced nodal, and raw dual-load Ritz coordinate bridge data

On a two-dimensional `2N × 2N` periodic Q1 mesh (`h = 1 / (2N)`), the raw
dual-load nodal Ritz operator `q1PeriodicNodalRitz2D N` is conjugate to the
physical mass-coordinate Ritz operator `q1PeriodicRitz2D N` via `q1PeriodicFrame2D (2N)`.
Scaling `q1PeriodicFrame2D (2N)` by `h = 1 / (2N)` defines the dimensionless
reduced synthesis frame `q1PeriodicReducedFrame2D (2N)`, connecting the physical
mass-coordinate Ritz operator to the paper's reduced nodal Ritz operator
`q1PeriodicReducedRitz2D N = h^2 • q1PeriodicNodalRitz2D N` and its executed
counterparts `q1PeriodicExecutedReducedRitz2D` and `q1PeriodicExecutedNodalRitz2D`.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

/-- Dimensionless 2D reduced mass-coordinate synthesis frame `(1 / N) • q1PeriodicFrame2D N`. -/
noncomputable def q1PeriodicReducedFrame2D (N : ℕ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  ((1 / (N : ℝ) : ℝ) : ℂ) • q1PeriodicFrame2D N

/-- Two-level Ritz correction operator in the paper's 2D reduced nodal coordinates (`h = 1 / (2N)`). -/
noncomputable def q1PeriodicReducedRitz2D (N : ℕ) [NeZero N] :
    Matrix (Fin (2 * N) × Fin (2 * N)) (Fin (2 * N) × Fin (2 * N)) ℂ :=
  (((1 / ((2 * N : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) • q1PeriodicNodalRitz2D N

/-- Executed two-level Ritz operator transported to the paper's 2D reduced nodal coordinates. -/
noncomputable def q1PeriodicExecutedReducedRitz2D (N : ℕ) [NeZero N] (B d b : ℕ) :
    Matrix (Fin (2 * N) × Fin (2 * N)) (Fin (2 * N) × Fin (2 * N)) ℂ :=
  q1PeriodicReducedFrame2D (2 * N) *
    q1PeriodicExecutedRitz2D N B d b *
    (q1PeriodicReducedFrame2D (2 * N))ᴴ

/-- Executed two-level Ritz operator transported to the 2D raw dual-load nodal coordinates. -/
noncomputable def q1PeriodicExecutedNodalRitz2D (N : ℕ) [NeZero N] (B d b : ℕ) :
    Matrix (Fin (2 * N) × Fin (2 * N)) (Fin (2 * N) × Fin (2 * N)) ℂ :=
  q1PeriodicFrame2D (2 * N) *
    q1PeriodicExecutedRitz2D N B d b *
    (q1PeriodicFrame2D (2 * N))ᴴ

end QuantumAlgorithmResearch.RitzQuantumAccess
